import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace PolynomialRingsNs2148

def A {k : Type} [Field k] (β κ : k) : Polynomial k :=
  Polynomial.C (β ^ 2) - Polynomial.C κ * Polynomial.X ^ 2

def B {k : Type} [Field k] (δ β κ : k) : Polynomial k :=
  Polynomial.C (δ / β ^ 2) * Polynomial.X ^ 2 + Polynomial.C κ

def artinGaloisDef_864 {k L : Type} [Field k] [Field L] [Algebra k L] (σ β : k) (p q : L) : Fin 4 → L :=
  ![algebraMap k L (1 / 2) * (p * q + 1), algebraMap k L (1 / (2 * σ)) * (p * q - 1),
    algebraMap k L (1 / β) * p, q]

theorem zmodZmodDef {k : Type} [Field k] (σ δ β κ : k) (G : MvPolynomial (Fin 4) k) :
    ∃ (m : ℕ) (e o : Polynomial k), ∀ (L : Type) [Field L] [Algebra k L] (p q : L),
      q ^ 2 * Polynomial.aeval p (A β κ) + Polynomial.aeval p (B δ β κ) = 0 →
      Polynomial.aeval p (A β κ) ^ m * MvPolynomial.aeval (artinGaloisDef_864 σ β p q) G =
        Polynomial.aeval p e + q * Polynomial.aeval p o := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, 0, fun L _ _ p q _ => by simp⟩
  | add CoreArithmeticNs3954 G2 h1 h2 =>
    obtain ⟨m1, e1, matrix_linear_le_lem_2040, h1⟩ := h1
    obtain ⟨log_sum_prod_exists_lem, e2, polynomial_rings_le_lem_1078, h2⟩ := h2
    refine ⟨m1 + log_sum_prod_exists_lem, A β κ ^ log_sum_prod_exists_lem * e1 + A β κ ^ m1 * e2, A β κ ^ log_sum_prod_exists_lem * matrix_linear_le_lem_2040 + A β κ ^ m1 * polynomial_rings_le_lem_1078,
      fun L _ _ p q hr => ?_⟩
    have g1 := h1 L p q hr
    have g2 := h2 L p q hr
    simp only [map_add, map_mul, map_pow]
    linear_combination (Polynomial.aeval p (A β κ)) ^ log_sum_prod_exists_lem * g1 +
      (Polynomial.aeval p (A β κ)) ^ m1 * g2
  | mul_X G i h =>
    obtain ⟨m, e, o, h⟩ := h
    fin_cases i
    · refine ⟨m + 1, Polynomial.C (1 / 2) * (A β κ * e - B δ β κ * Polynomial.X * o),
        Polynomial.C (1 / 2) * (A β κ * (Polynomial.X * e + o)), fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.aeval_X]
      show _ * (_ * (algebraMap k L (1 / 2) * (p * q + 1))) = _
      linear_combination (Polynomial.aeval p (A β κ) * (algebraMap k L (1 / 2) * (p * q + 1))) * g
        + (algebraMap k L (1 / 2) * p * Polynomial.aeval p o) * hr
    · refine ⟨m + 1, Polynomial.C (1 / (2 * σ)) * (-(A β κ * e) - B δ β κ * Polynomial.X * o),
        Polynomial.C (1 / (2 * σ)) * (A β κ * (Polynomial.X * e - o)),
        fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, map_sub, map_neg, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.aeval_X]
      show _ * (_ * (algebraMap k L (1 / (2 * σ)) * (p * q - 1))) = _
      linear_combination
        (Polynomial.aeval p (A β κ) * (algebraMap k L (1 / (2 * σ)) * (p * q - 1))) * g
        + (algebraMap k L (1 / (2 * σ)) * p * Polynomial.aeval p o) * hr
    · refine ⟨m + 1, Polynomial.C (1 / β) * (A β κ * Polynomial.X * e),
        Polynomial.C (1 / β) * (A β κ * Polynomial.X * o), fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.aeval_X]
      show _ * (_ * (algebraMap k L (1 / β) * p)) = _
      linear_combination (Polynomial.aeval p (A β κ) * (algebraMap k L (1 / β) * p)) * g
    · refine ⟨m + 1, -(B δ β κ * o), A β κ * e, fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, map_neg, MvPolynomial.aeval_X]
      show _ * (_ * q) = _
      linear_combination (Polynomial.aeval p (A β κ) * q) * g + Polynomial.aeval p o * hr


theorem matrix_linear_eq_lem_5798 {k L : Type} [Field k] [CommRing L] [Algebra k L]
    {G : MvPolynomial (Fin 4) k} {n : ℕ} (hG : G.IsHomogeneous n) (c : L) (y : Fin 4 → L) :
    MvPolynomial.aeval (c • y) G = c ^ n * MvPolynomial.aeval y G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d.degree = n := by
    have := hG (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← hd']
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

theorem artin_galois_eq_lem_84 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {x : L}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k L c = x :=
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))

theorem polynomial_rings_exists_lem_588 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {x : L} {d : k}
    (h : x ^ 2 = algebraMap k L d) : ∃ c : k, algebraMap k L c = x := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq d (n := 2) (by norm_num)
  have h2 : (x - algebraMap k L t) * (x + algebraMap k L t) = 0 := by
    rw [← ht, map_pow] at h
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact ⟨t, by linear_combination -h3⟩
  · exact ⟨-t, by rw [map_neg]; linear_combination -h3⟩

theorem polynomial_rings_not_lem_36 {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (c : L)
    (v : Fin 4 → k) (h : ∀ i, a i = c * algebraMap k L (v i)) : ¬ PolynomialRingsNs910 k a := by
  rintro ⟨i, j, ht⟩
  apply ht
  rw [h i, h j]
  by_cases hc : c = 0
  · simp only [hc, zero_mul, div_zero]
    exact isAlgebraic_zero
  · rw [mul_div_mul_left _ _ hc, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem polynomial_rings_prop_lem_620 {k L : Type} [Field k] [Field L] [Algebra k L] {δ β γ : k}
    {y : Fin 4 → L} (hy : IsAbelianHeightsEqPred604 δ β γ y) (c : L) : IsAbelianHeightsEqPred604 δ β γ (c • y) := by
  obtain ⟨h1, h2⟩ := hy
  simp only [Algebra.smul_def] at h1 h2
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    linear_combination c ^ 2 * h1
  · simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    linear_combination c ^ 2 * h2

theorem matrix_linear_ne_zero_lem_834 {k : Type} [Field k] [CharZero k] {δ β γ σ κ : k} (hδ : δ ^ 2 = -2) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2) (hκ : κ * (4 * σ) = δ * γ) (t : k)
    (ht : κ * t ^ 2 = β ^ 2) : δ / β ^ 2 * t ^ 2 + κ ≠ 0 := by
  intro H
  have hdb : δ / β ^ 2 * β ^ 2 = δ := div_mul_cancel₀ δ (pow_ne_zero 2 hβ)
  have e1 : δ + κ ^ 2 = 0 := by linear_combination κ * H - (δ / β ^ 2) * ht - hdb
  have e2 : (16 * κ ^ 2 - δ ^ 3) * σ ^ 2 = 0 := by
    linear_combination (κ * (4 * σ) + δ * γ) * hκ - δ ^ 2 * hs
  have matrix_linear_eq_lem_9940 : 16 * κ ^ 2 - δ ^ 3 = 0 :=
    (mul_eq_zero.mp e2).resolve_right (pow_ne_zero 2 hσ)
  have matrix_linear_eq_lem_662 : δ * 14 = 0 := by linear_combination 16 * e1 - matrix_linear_eq_lem_9940 - δ * hδ
  have prop_fld_1244 : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ
  exact prop_fld_1244 ((mul_eq_zero.mp matrix_linear_eq_lem_662).resolve_right (by norm_num))

theorem polynomial_rings_eq_zero_of_poly_lem {k : Type} [Field k] (δ β κ r : k) (hr : κ * r ^ 2 = β ^ 2) (h_le_hyp_7764 : r + r ≠ 0)
    (hκ : κ ≠ 0) (hB : (B δ β κ).eval r ≠ 0) (e o : Polynomial k)
    (h : e ^ 2 * A β κ + B δ β κ * o ^ 2 = 0) : e = 0 ∧ o = 0 := by
  have hA : A β κ = Polynomial.C (-κ) *
      ((Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r)) := by
    simp only [A, ← hr, map_mul, map_pow, map_neg]
    ring
  have hX : (Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_add_C_ne_zero r)
  have h_ne_zero_hyp_1368 : A β κ ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (by simpa using hκ) hX
  have hB0 : B δ β κ ≠ 0 := fun h0 => hB (by rw [h0, Polynomial.eval_zero])
  have h_le_hyp_14552 : Polynomial.rootMultiplicity r (A β κ) = 1 := by
    rw [hA, Polynomial.rootMultiplicity_mul (hA ▸ h_ne_zero_hyp_1368), Polynomial.rootMultiplicity_C,
      Polynomial.rootMultiplicity_mul hX, Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero]
    simpa [Polynomial.IsRoot] using h_le_hyp_7764
  have h_abs_le_hyp_60 : Polynomial.rootMultiplicity r (-B δ β κ) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hB)
  by_cases ho : o = 0
  · subst ho
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, mul_eq_zero, pow_eq_zero_iff, h_ne_zero_hyp_1368, or_false] at h
    exact ⟨h, rfl⟩
  · exfalso
    have h' : e * e * A β κ = -B δ β κ * (o * o) := by linear_combination h
    have hne2 : -B δ β κ * (o * o) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hB0) (mul_ne_zero ho ho)
    have he : e ≠ 0 := by
      rintro rfl
      exact hne2 (by rw [← h']; ring)
    have m1 := Polynomial.rootMultiplicity_mul (x := r) (h' ▸ hne2)
    have log_sum_prod_exists_lem := Polynomial.rootMultiplicity_mul (x := r) hne2
    have abelian_heights_eq_lem_2914 := Polynomial.rootMultiplicity_mul (x := r) (mul_ne_zero he he)
    have val_fld_1812 := Polynomial.rootMultiplicity_mul (x := r) (mul_ne_zero ho ho)
    rw [h'] at m1
    omega


theorem artin_galois_eq_lem_7100 {k L : Type} [Field k] [Field L] [Algebra k L] {δ β γ σ κ : k} (hδ : δ ≠ 0)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (h2 : (2 : k) ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2)
    (hκ : κ * (4 * σ) = δ * γ) {y : Fin 4 → L} (hy : IsAbelianHeightsEqPred604 δ β γ y)
    (h1 : y 0 - algebraMap k L σ * y 1 = 1) :
    artinGaloisDef_864 σ β (algebraMap k L β * y 2) (y 3) = y ∧
      y 3 ^ 2 * Polynomial.aeval (algebraMap k L β * y 2) (A β κ) +
        Polynomial.aeval (algebraMap k L β * y 2) (B δ β κ) = 0 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [Algebra.smul_def, map_mul, map_pow] at e1 e2
  have hs' := congrArg (algebraMap k L) hs
  have hκ' := congrArg (algebraMap k L) hκ
  simp only [map_mul, map_pow, map_ofNat] at hs' hκ'
  have hD : algebraMap k L δ ≠ 0 := (map_ne_zero _).mpr hδ
  have hsum : y 0 + algebraMap k L σ * y 1 = algebraMap k L β * y 2 * y 3 := by
    have h3 : algebraMap k L δ *
        (y 0 + algebraMap k L σ * y 1 - algebraMap k L β * y 2 * y 3) = 0 := by
      linear_combination e1 - y 1 ^ 2 * hs' -
        algebraMap k L δ * (y 0 + algebraMap k L σ * y 1) * h1
    linear_combination (mul_eq_zero.mp h3).resolve_left hD
  have hh : algebraMap k L (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap k L) 2, ← map_mul, one_div, inv_mul_cancel₀ h2, map_one]
  have ht : algebraMap k L (1 / (2 * σ)) * (2 * algebraMap k L σ) = 1 := by
    rw [← map_ofNat (algebraMap k L) 2, ← map_mul, ← map_mul, one_div,
      inv_mul_cancel₀ (mul_ne_zero h2 hσ), map_one]
  have hu : algebraMap k L (1 / β) * algebraMap k L β = 1 := by
    rw [← map_mul, one_div, inv_mul_cancel₀ hβ, map_one]
  have hdb : algebraMap k L (δ / β ^ 2) * algebraMap k L β ^ 2 = algebraMap k L δ := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ δ (pow_ne_zero 2 hβ)]
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    · show algebraMap k L (1 / 2) * (algebraMap k L β * y 2 * y 3 + 1) = y 0
      linear_combination (-algebraMap k L (1 / 2)) * hsum + (-algebraMap k L (1 / 2)) * h1 +
        y 0 * hh
    · show algebraMap k L (1 / (2 * σ)) * (algebraMap k L β * y 2 * y 3 - 1) = y 1
      linear_combination (-algebraMap k L (1 / (2 * σ))) * hsum +
        algebraMap k L (1 / (2 * σ)) * h1 + y 1 * ht
    · show algebraMap k L (1 / β) * (algebraMap k L β * y 2) = y 2
      linear_combination y 2 * hu
    · rfl
  · simp only [A, B, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    linear_combination e2 - y 0 * y 1 * hκ' +
      algebraMap k L κ * (y 0 + algebraMap k L σ * y 1 + algebraMap k L β * y 2 * y 3) * hsum -
      algebraMap k L κ * (y 0 - algebraMap k L σ * y 1 + 1) * h1 + y 2 ^ 2 * hdb

theorem artin_galois_eq_lem_56 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {u w : k}
    (hu : u ≠ 0) {x y : L} (hy : y ≠ 0)
    (h : algebraMap k L u * x ^ 2 = algebraMap k L w * y ^ 2) :
    ∃ t : k, x = algebraMap k L t * y := by
  have hU : algebraMap k L u ≠ 0 := (map_ne_zero _).mpr hu
  obtain ⟨t, ht⟩ := polynomial_rings_exists_lem_588 (x := x / y) (d := w / u) (by
    rw [map_div₀, div_pow, div_eq_div_iff (pow_ne_zero 2 hy) hU]
    linear_combination h)
  exact ⟨t, by rw [ht, div_mul_cancel₀ x hy]⟩

theorem polynomial_rings_ne_zero_lem_298 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {δ β γ σ : k} (hδ : δ ≠ 0) (hβ : β ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2) {a : Fin 4 → L}
    (hm : PolynomialRingsNs910 k a) (ha : IsAbelianHeightsEqPred604 δ β γ a) : a 0 - algebraMap k L σ * a 1 ≠ 0 := by
  intro h0
  obtain ⟨e1, e2⟩ := ha
  simp only [Algebra.smul_def, map_mul, map_pow] at e1 e2
  have hs' := congrArg (algebraMap k L) hs
  simp only [map_mul, map_pow] at hs'
  have hD : algebraMap k L δ ≠ 0 := (map_ne_zero _).mpr hδ
  have hB : algebraMap k L β ≠ 0 := (map_ne_zero _).mpr hβ
  have ha0 : a 0 = algebraMap k L σ * a 1 := by linear_combination h0
  have h23 : algebraMap k L δ * algebraMap k L β * (a 2 * a 3) = 0 := by
    rw [← e1, ha0]
    linear_combination a 1 ^ 2 * hs'
  have h_eq_hyp_7186 := (mul_eq_zero.mp h23).resolve_left (mul_ne_zero hD hB)
  by_cases h1 : a 1 = 0
  · have h_step_hyp_21172 : a 0 = 0 := by rw [ha0, h1, mul_zero]
    have hz : a 2 = 0 ∧ a 3 =     0 := by
      rw [h_step_hyp_21172, h1] at e2
      rcases mul_eq_zero.mp h_eq_hyp_7186 with h2 | h3
      · refine ⟨h2, ?_⟩
        rw [h2] at e2
        have : algebraMap k L     β ^ 2 * a 3 ^ 2 = 0 := by linear_combination e2
        exact pow_eq_zero_iff     (n := 2) (by norm_num) |>.mp
          ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hB))
      · refine ⟨?_, h3⟩
        rw [h3] at e2
        have : algebraMap k L     δ * a 2 ^ 2 = 0 := by linear_combination e2
        exact pow_eq_zero_iff     (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hD)
    apply polynomial_rings_not_lem_36 a 0 0 _ hm
    intro i
    fin_cases i
    · simpa using h_step_hyp_21172
    · simpa using h1
    · simpa using hz.1
    · simpa using hz.2
  rcases mul_eq_zero.mp h_eq_hyp_7186 with h2 | h3
  · obtain ⟨t, ht⟩ := artin_galois_eq_lem_56 (u := β ^ 2) (w := δ * γ * σ) (pow_ne_zero 2 hβ) h1 (x := a 3) (by
      rw [h2, ha0] at e2
      simp only [map_mul, map_pow]
      linear_combination e2)
    apply polynomial_rings_not_lem_36 a (a 1) ![σ, 1, 0, t] _ hm
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ha0
    · simp
    · simpa using h2
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      linear_combination ht
  · obtain ⟨t, ht⟩ := artin_galois_eq_lem_56 (u := δ) (w := δ * γ * σ) hδ h1 (x := a 2) (by
      rw [h3, ha0] at e2
      simp only [map_mul]
      linear_combination e2)
    apply polynomial_rings_not_lem_36 a (a 1) ![σ, 1, t, 0] _ hm
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ha0
    · simp
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      linear_combination ht
    · simpa using h3

theorem polynomial_rings_eq_lem_5974 {k L : Type} [Field k] [Field L] [Algebra k L] (σ β p q : k) :
    artinGaloisDef_864 σ β (algebraMap k L p) (algebraMap k L q) = fun i => algebraMap k L (artinGaloisDef_864 σ β p q i) := by
  funext i
  fin_cases i <;> simp [artinGaloisDef_864]


theorem fourCycleEndpoints {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L]
    {δ β γ σ : k} (hδ2 : δ ^ 2 = -2) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2)
    {a : Fin 4 → L} (hm : PolynomialRingsNs910 k a) (ha : IsAbelianHeightsEqPred604 δ β γ a) {n : ℕ}
    {G : MvPolynomial (Fin 4) k} (hG : G.IsHomogeneous n) (h_le_hyp_4510 : MvPolynomial.aeval a G = 0)
    {x : Fin 4 → k} (hx : IsAbelianHeightsEqPred604 δ β γ x) (hx0 : x 0 - σ * x 1 ≠ 0) :
    MvPolynomial.eval x G = 0 := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ2
  have hσ : σ ≠ 0 := by
    rintro rfl
    apply hγ
    have : γ ^ 2 = 0 := by linear_combination -hs
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h_ne_zero_hyp_540 : (4 : k) * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
  obtain ⟨κ, h_step_hyp_31482⟩ : ∃ κ : k, κ = δ * γ / (4 * σ) := ⟨_, rfl⟩
  have hκ : κ * (4 * σ) = δ * γ := by rw [h_step_hyp_31482, div_mul_cancel₀ _ h_ne_zero_hyp_540]
  have h_le_hyp_5262 : κ ≠ 0 := by
    rw [h_step_hyp_31482]
    exact div_ne_zero (mul_ne_zero hδ hγ) h_ne_zero_hyp_540
  obtain ⟨m, e, o, h_step_hyp_26672⟩ := zmodZmodDef σ δ β κ G
  have hA_ne : ∀ t : k, Polynomial.eval t (A β κ) = 0 → Polynomial.eval t (B δ β κ) ≠ 0 := by
    intro t ht
    simp only [A, B, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at ht ⊢
    exact matrix_linear_ne_zero_lem_834 hδ2 hβ hσ hs hκ t (by linear_combination -ht)
  have hc := polynomial_rings_ne_zero_lem_298 hδ hβ hs hm ha
  have ha' := polynomial_rings_prop_lem_620 ha (a 0 - algebraMap k L σ * a 1)⁻¹
  have h_step_hyp_62540 : ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 0 -
      algebraMap k L σ * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 1 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination inv_mul_cancel₀ hc
  obtain ⟨hya, hra⟩ := artin_galois_eq_lem_7100 hδ hβ hσ h2 hs hκ ha' h_step_hyp_62540
  have h_step_hyp_6448 : MvPolynomial.aeval ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) G = 0 := by
    rw [matrix_linear_eq_lem_5798 hG, h_le_hyp_4510, mul_zero]
  have h_ne_hyp_284 := h_step_hyp_26672 L _ _ hra
  rw [hya, h_step_hyp_6448, mul_zero] at h_ne_hyp_284
  have IsConvexMeasureExistsPred82 : Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2)
      (e ^ 2 * A β κ + B δ β κ * o ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow]
    linear_combination
      -(Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) e -
        ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 3 *
        Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) o) *
        Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) (A β κ) *
        h_ne_hyp_284 +
      Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) o ^ 2 *
        hra
  by_cases hz : e ^ 2 * A β κ + B δ β κ * o ^ 2 = 0
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 / κ) (n := 2) (by norm_num)
    have hr' : κ * r ^ 2 = β ^ 2 := by rw [hr, mul_div_cancel₀ _ h_le_hyp_5262]
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply hβ
      have : β ^ 2 = 0 := by linear_combination -hr'
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have h_step_hyp_28524 : Polynomial.eval r (A β κ) = 0 := by
      simp only [A, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination -hr'
    have h_le_hyp_7764 : r + r ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero h2 hr0
    obtain ⟨he, ho⟩ := polynomial_rings_eq_zero_of_poly_lem δ β κ r hr' h_le_hyp_7764 h_le_hyp_5262 (hA_ne r h_step_hyp_28524) e o hz
    have hx' := polynomial_rings_prop_lem_620 hx (x 0 - σ * x 1)⁻¹
    have h1x : ((x 0 - σ * x 1)⁻¹ • x) 0 - algebraMap k k σ * ((x 0 - σ * x 1)⁻¹ • x) 1 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self_apply]
      linear_combination inv_mul_cancel₀ hx0
    obtain ⟨hyx, hrx⟩ := artin_galois_eq_lem_7100 hδ hβ hσ h2 hs hκ hx' h1x
    have hx2 := h_step_hyp_26672 k _ _ hrx
    rw [hyx, he, ho, map_zero, mul_zero, add_zero] at hx2
    have hAx : Polynomial.aeval (algebraMap k k β * ((x 0 - σ * x 1)⁻¹ • x) 2) (A β κ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at hrx
      rw [Polynomial.coe_aeval_eq_eval] at h0 hrx
      exact hA_ne _ h0 hrx
    have hx3 : MvPolynomial.aeval ((x 0 - σ * x 1)⁻¹ • x) G = 0 :=
      (mul_eq_zero.mp hx2).resolve_left (pow_ne_zero _ hAx)
    have hxx : x = (x 0 - σ * x 1) • ((x 0 - σ * x 1)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]
    show MvPolynomial.aeval x G = 0
    rw [hxx, matrix_linear_eq_lem_5798 hG, hx3, mul_zero]
  · exfalso
    obtain ⟨c0, hc0⟩ := artin_galois_eq_lem_84 ⟨_, hz, IsConvexMeasureExistsPred82⟩
    have hAa := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := L) c0 (A β κ)
    have h_step_hyp_42998 := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := L) c0 (B δ β κ)
    rw [hc0] at hAa h_step_hyp_42998
    rw [hAa, h_step_hyp_42998] at hra
    have h_ne_zero_hyp_1368 : (A β κ).eval c0 ≠ 0 := by
      intro h0
      apply hA_ne c0 h0
      rw [h0, map_zero, mul_zero, zero_add] at hra
      exact (map_eq_zero_iff _ (algebraMap k L).injective).mp hra
    obtain ⟨d0, core_arithmetic_exists_lem_828⟩ := polynomial_rings_exists_lem_588 (x := ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 3)
      (d := -(B δ β κ).eval c0 / (A β κ).eval c0) (by
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero _).mpr h_ne_zero_hyp_1368)]
        linear_combination hra)
    apply polynomial_rings_not_lem_36 a (a 0 - algebraMap k L σ * a 1) (artinGaloisDef_864 σ β c0 d0) _ hm
    intro i
    have hi := congrFun hya i
    rw [← hc0, ← core_arithmetic_exists_lem_828, polynomial_rings_eq_lem_5974] at hi
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem core_arithmetic_eq_zero_lem_680 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] {δ β γ σ : k}
    (hδ : δ ≠ 0) (hβ : β ≠ 0) (hσ : σ ≠ 0) {x : Fin 4 → k} (hx : IsAbelianHeightsEqPred604 δ β γ x)
    (h0 : x 0 - σ * x 1 = 0) (h_deriv_hyp_28 : x 0 - -σ * x 1 = 0) {a : Fin 4 → L} {n : ℕ}
    {G : MvPolynomial (Fin 4) k} (hG : G.IsHomogeneous n) (h_le_hyp_4510 : MvPolynomial.aeval a G = 0) :
    MvPolynomial.eval x G = 0 := by
  have hx1 : x 1 = 0 := by
    have h3 : (2 * σ) * x 1 = 0 := by linear_combination h_deriv_hyp_28 - h0
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero hσ)
  have hx0 : x 0 = 0 := by linear_combination h0 + σ * hx1
  obtain ⟨e1, e2⟩ := hx
  simp only [smul_eq_mul] at e1 e2
  rw [hx0, hx1] at e1 e2
  have h23 : δ * β * (x 2 * x 3) = 0 := by linear_combination -e1
  have hz : x 2 = 0 ∧ x 3 = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left (mul_ne_zero hδ hβ)) with h2 | h3
    · refine ⟨h2, ?_⟩
      have h4 : β ^ 2 * x 3 ^ 2 = 0 := by rw [h2] at e2; linear_combination e2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 hβ))
    · refine ⟨?_, h3⟩
      have h4 : δ * x 2 ^ 2 = 0 := by rw [h3] at e2; linear_combination e2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h4).resolve_left hδ)
  have hxz : x = fun _ => 0 := by
    funext i
    fin_cases i
    exacts [hx0, hx1, hz.1, hz.2]
  have h_eq_hyp_4474 := matrix_linear_eq_lem_5798 hG (0 : L) a
  rw [h_le_hyp_4510, mul_zero] at h_eq_hyp_4474
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (0 : L) • a = algebraMap k L ∘ (fun _ : Fin 4 => (0 : k)) := by
    funext i
    simp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, MvPolynomial.aeval_algebraMap_apply] at h_eq_hyp_4474
  rw [hxz]
  have h_mem_hyp_168 := (map_eq_zero_iff _ (algebraMap k L).injective).mp h_eq_hyp_4474
  exact h_mem_hyp_168

theorem polynomial_rings_prop_lem_1256 {k L : Type} [Field k] [Field L] [Algebra k L] {δ β γ : k} {a : Fin 4 → L}
    (ha : IsAbelianHeightsEqPred604 δ β γ a) {x : Fin 4 → k} (hx : x ∈ cone_2 k a) : IsAbelianHeightsEqPred604 δ β γ x := by
  obtain ⟨e1, e2⟩ := ha
  simp only [Algebra.smul_def, map_mul, map_pow] at e1 e2
  simp only [cone_2, Set.mem_ofPred_eq] at hx
  have val_fld_2938 : (MvPolynomial.C δ * MvPolynomial.X 0 ^ 2 - MvPolynomial.C (γ ^ 2) *
      MvPolynomial.X 1 ^ 2 - MvPolynomial.C (δ * β) * (MvPolynomial.X 2 * MvPolynomial.X 3) :
      MvPolynomial (Fin 4) k).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).sub
      (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _)).sub
      (((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).C_mul _)
  have val_fld_4718 : (MvPolynomial.C δ * MvPolynomial.X 2 ^ 2 + MvPolynomial.C (β ^ 2) *
      MvPolynomial.X 3 ^ 2 - MvPolynomial.C (δ * γ) * (MvPolynomial.X 0 * MvPolynomial.X 1) :
      MvPolynomial (Fin 4) k).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).add
      (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _)).sub
      (((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).C_mul _)
  have f1 := hx 2 _ val_fld_2938 (by
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    linear_combination e1)
  have f2 := hx 2 _ val_fld_4718 (by
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    linear_combination e2)
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at f1 f2
  exact ⟨by simp only [smul_eq_mul]; linear_combination f1,
    by simp only [smul_eq_mul]; linear_combination f2⟩

end PolynomialRingsNs2148

theorem PolynomialRingsNs2148 : AbsStruct116 := by
  intro k L _ _ _ _ _ δ β γ a hδ2 h_step_hyp_45634 h_step_hyp_31206 hm ha
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at h_step_hyp_45634
  have hγ : γ ≠ 0 := by
    rintro rfl
    norm_num at h_step_hyp_31206
  have hδ : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ2
  ext x
  constructor
  · intro hx
    exact PolynomialRingsNs2148.polynomial_rings_prop_lem_1256 ha hx
  · intro hx
    simp only [cone_2, Set.mem_ofPred_eq]
    intro n G hG h_le_hyp_4510
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) (n := 2) (by norm_num)
    have hs : δ * σ ^ 2 = γ ^ 2 := by rw [hσ, mul_div_cancel₀ _ hδ]
    have hs' : δ * (-σ) ^ 2 = γ ^ 2 := by rw [neg_sq]; exact hs
    have h_le_hyp_11494 : σ ≠ 0 := by
      rintro rfl
      apply hγ
      have : γ ^ 2 = 0 := by linear_combination -hs
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    by_cases h0 : x 0 - σ * x 1 = 0
    · by_cases h_deriv_hyp_28 : x 0 - -σ * x 1 = 0
      · exact PolynomialRingsNs2148.core_arithmetic_eq_zero_lem_680 hδ hβ h_le_hyp_11494 hx h0 h_deriv_hyp_28 hG h_le_hyp_4510
      · exact PolynomialRingsNs2148.fourCycleEndpoints hδ2 hβ hγ hs' hm ha hG h_le_hyp_4510 hx h_deriv_hyp_28
    · exact PolynomialRingsNs2148.fourCycleEndpoints hδ2 hβ hγ hs hm ha hG h_le_hyp_4510 hx h0

end Arithmetic2.PlaneOctic
