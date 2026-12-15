module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial

namespace PolynomialRingsValuedNs

variable {Ω : Type} [Field Ω] {c : ℕ}

def sumDef_552 (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j

lemma polynomial_rings_eq_lem_3104 (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    sumDef_552 ρ (a + b) = sumDef_552 ρ a + sumDef_552 ρ b := by
  simp [sumDef_552, add_mul, Finset.sum_add_distrib]

lemma polynomial_rings_eq_zero_lem_274 (ρ : Fin c → Ω) (j : Fin c) : sumDef_552 ρ (Finsupp.single j 1) = ρ j := by
  simp [sumDef_552, Finsupp.single_apply]

lemma mvpoly_poly_eq_zero_lem_176 (ρ : Fin c → Ω) : sumDef_552 ρ 0 = 0 := by simp [sumDef_552]

def mvpolyPolyDef_18 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (sumDef_552 ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma polynomial_rings_eq_lem_5748 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    mvpolyPolyDef_18 D ρ (monomial α x) = monomial α (D x + sumDef_552 ρ α * x) := by
  simp [mvpolyPolyDef_18, MvPolynomial.monomial]

lemma polynomial_rings_eq_lem_4722 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    mvpolyPolyDef_18 D ρ (C x) = C (D x) := by
  rw [C_apply, polynomial_rings_eq_lem_5748, mvpoly_poly_eq_zero_lem_176, zero_mul, add_zero, ← C_apply]

lemma mvpoly_poly_eq_zero_lem_198 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    mvpolyPolyDef_18 D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, polynomial_rings_eq_lem_5748, Derivation.map_one_eq_zero, mvpoly_poly_eq_zero_lem_176]
  simp

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1368 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    mvpolyPolyDef_18 D ρ (f * g) = f * mvpolyPolyDef_18 D ρ g + g * mvpolyPolyDef_18 D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, polynomial_rings_eq_lem_5748, polynomial_rings_eq_lem_5748, polynomial_rings_eq_lem_5748,
        monomial_mul_monomial, monomial_mul_monomial,
        add_comm b a, ← map_add, polynomial_rings_eq_lem_3104, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring

lemma sum_prod_mem_of_mvpoly_poly_lem_14 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    mvpolyPolyDef_18 D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, mvpolyPolyDef_18 D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_eq_zero_lem_198]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, polynomial_rings_eq_of_mvpoly_poly_lem_1368, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma coeff_eq_of_mvpoly_poly_lem_32 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (mvpolyPolyDef_18 D ρ f).coeff α = D (f.coeff α) + sumDef_552 ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [polynomial_rings_eq_lem_5748, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring

def mvpolyPolySumDef_74 {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j

lemma polynomial_rings_eq_lem_446 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (mvpolyPolySumDef_74 b₀ b) = mvpolyPolySumDef_74 (f b₀) (fun j => f (b j)) := by
  simp [mvpolyPolySumDef_74]

lemma polynomial_rings_eq_lem_4316 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    mvpolyPolyDef_18 D ρ (mvpolyPolySumDef_74 b₀ b) = mvpolyPolySumDef_74 (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [mvpolyPolySumDef_74, map_add, map_sum, C_mul_X_eq_monomial, polynomial_rings_eq_lem_5748, polynomial_rings_eq_zero_lem_274, polynomial_rings_eq_lem_4722]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]

lemma polynomial_rings_eq_lem_192 (b₀ e₀ h_step_hyp_35452 t : Ω) (b e b' : Fin c → Ω) :
    mvpolyPolySumDef_74 b₀ b + C t * mvpolyPolySumDef_74 e₀ e - mvpolyPolySumDef_74 h_step_hyp_35452 b' =
      mvpolyPolySumDef_74 (b₀ + t * e₀ - h_step_hyp_35452) (fun j => b j + t * e j - b' j) := by
  simp only [mvpolyPolySumDef_74, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring


section Valued

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

lemma val_lt_lem_310 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb

lemma val_iff_lem_430 (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

variable {O} {N : ℕ} (𝒲 : CoreArithmeticNs88 O N)

open Classical in
def polynomialRingsDef_708 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : CoreArithmeticNs88 O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0

lemma polynomial_rings_eq_lem_5012 {y : Ω} (hy : y ∈ 𝒲.H) : (polynomialRingsDef_708 𝒲 y : Ω) = 𝒲.ch y := by
  unfold polynomialRingsDef_708
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h

def polynomialRingsDef_218 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : CoreArithmeticNs88 O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (polynomialRingsDef_708 𝒲 y)

lemma val_ne_zero_lem_114 {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)

lemma polynomial_rings_eq_zero_of_val_lem {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (val_iff_lem_430 O _).1 ?_⟩
  rwa [polynomial_rings_eq_lem_5012 𝒲 hH]

lemma polynomial_rings_mem_lem_508 {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 (y * y') = polynomialRingsDef_218 𝒲 y + polynomialRingsDef_218 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (polynomialRingsDef_708 𝒲 (y * y') - polynomialRingsDef_708 𝒲 y - polynomialRingsDef_708 𝒲 y') = 0 := by
    refine (val_iff_lem_430 O _).1 ?_
    simpa [polynomial_rings_eq_lem_5012 𝒲 hm, polynomial_rings_eq_lem_5012 𝒲 hy, polynomial_rings_eq_lem_5012 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold polynomialRingsDef_218
  linear_combination h0

lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 1 = 0 := polynomial_rings_eq_zero_of_val_lem 𝒲 (map_one _)

lemma polynomial_rings_eq_zero_lem_24 : (-1 : Ω) ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 (-1) = 0 :=
  polynomial_rings_eq_zero_of_val_lem 𝒲 (by rw [Valuation.map_neg, map_one])

lemma polynomial_rings_mem_lem_262 {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 y⁻¹ = -polynomialRingsDef_218 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (polynomial_rings_mem_lem_508 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (val_ne_zero_lem_114 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h

lemma polynomial_rings_mem_lem_368 {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 (y ^ k) = k * polynomialRingsDef_218 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := polynomial_rings_mem_lem_508 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring

lemma sum_prod_mem_lem_96 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ polynomialRingsDef_218 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, polynomialRingsDef_218 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := polynomial_rings_mem_lem_508 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩

lemma val_lt_lem_220 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact val_lt_lem_310 O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact val_lt_lem_310 O hle (𝒲.unit b heq).2

lemma val_lt_lem_100 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = polynomialRingsDef_218 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← polynomial_rings_eq_lem_5012 𝒲 hH]
    refine (val_iff_lem_430 O (T - polynomialRingsDef_708 𝒲 b)).2 ?_
    rw [map_sub, hT, polynomialRingsDef_218, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (val_lt_lem_310 O ((O.valuation_le_one_iff b).2 hb) h1)
    (val_lt_lem_220 𝒲 hb hH)

end Valued

section h_step_hyp_59486

variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)

lemma polynomial_rings_eq_lem_116 {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma polynomial_rings_ne_zero_lem_228 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

lemma abs_sum_prod_ne_zero_lem_2 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, polynomial_rings_eq_lem_116 D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma sum_prod_mem_lem_54 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      polynomial_rings_eq_lem_116 D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']

end h_step_hyp_59486

section CoreArithmeticNs2216

variable {K : Type} [Field K] {c : ℕ}

lemma sum_eq_lem_186 (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (mvpolyPolySumDef_74 b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [mvpolyPolySumDef_74]

lemma sum_mem_lem_1858 {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, mvpolyPolySumDef_74 0 (a l) = mvpolyPolySumDef_74 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [mvpolyPolySumDef_74, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def mvpolyPolySumDef_78 (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j

lemma polynomial_rings_eq_zero_lem_472 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (mvpolyPolySumDef_78 κ j₀) (mvpolyPolySumDef_74 1 κ) = 0 := by
  rw [mvpolyPolySumDef_74, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (mvpolyPolySumDef_78 κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [mvpolyPolySumDef_78, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [mvpolyPolySumDef_78, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC

lemma polynomial_rings_eq_lem_710 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (mvpolyPolySumDef_78 κ j₀) (mvpolyPolySumDef_74 b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, sum_eq_lem_186, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (mvpolyPolySumDef_78 κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [mvpolyPolySumDef_78, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [mvpolyPolySumDef_78, ← add_assoc] using h1
  have h0 := hx 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hb₀ : b j₀ = b₀ * κ j₀ := by
    field_simp at h0
    linear_combination -h0
  intro j
  by_cases hj : j = j₀
  · subst hj; exact hb₀
  have h1 := hx (Pi.single j 1)
  have hs1 : ∑ j' ∈ Finset.univ.erase j₀, κ j' * (Pi.single j (1 : K) : Fin c → K) j' = κ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  have det_eq_lem_132 : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, det_eq_lem_132, hb₀] at h1
  field_simp at h1
  linear_combination h1

lemma sum_eq_zero_of_mvpoly_poly_lem_10 {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = mvpolyPolySumDef_74 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = mvpolyPolySumDef_74 b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, mvpolyPolySumDef_74 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have h_ne_zero_hyp_1758 : mvpolyPolySumDef_74 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [sum_eq_lem_186, map_zero] at this
    simp at this
  have h_step_hyp_44198 : ∀ l ∉ S, aeval (mvpolyPolySumDef_78 κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (polynomial_rings_eq_lem_710 κ j₀ hκ b₀ b h)
  have h_ne_zero_hyp_832 : ∀ l ∉ S, L l ≠ 0 := fun l hl h => h_step_hyp_44198 l hl (by rw [h, map_zero])
  set m := S.card
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, L k = mvpolyPolySumDef_74 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | coeff_ne_zero_of_val_lem
  · simp [hS0]
  have deriv_coeff_nat_deg_le_lem_6 : mvpolyPolySumDef_74 1 κ ^ m = mvpolyPolySumDef_74 1 κ ^ (m - 1) * mvpolyPolySumDef_74 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 coeff_ne_zero_of_val_lem)]
  have h_mem_hyp_110 : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = mvpolyPolySumDef_74 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ h_ne_zero_hyp_1758
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, mvpoly_poly_tot_deg_le_lem_206, deriv_coeff_nat_deg_le_lem_6] at h1
    rw [h1]
    ring
  have h_mem_hyp_1930 : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = mvpolyPolySumDef_74 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (h_ne_zero_hyp_832 l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), mvpoly_poly_tot_deg_le_lem_206, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, mvpolyPolySumDef_74 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = mvpolyPolySumDef_74 1 κ ^ (m - 1) *
      (mvpolyPolySumDef_74 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        mvpolyPolySumDef_74 1 κ * ∑ l ∈ Sᶜ, mvpolyPolySumDef_74 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, mvpolyPolySumDef_74 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, mvpolyPolySumDef_74 0 (a l) * (mvpolyPolySumDef_74 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [h_mem_hyp_110 l hl]
    have e2 : ∑ l ∈ Sᶜ, mvpolyPolySumDef_74 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, mvpolyPolySumDef_74 0 (a l) * (mvpolyPolySumDef_74 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [h_mem_hyp_1930 l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← sum_mem_lem_1858, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [deriv_coeff_nat_deg_le_lem_6]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ h_ne_zero_hyp_1758)
  have h3 := congrArg (aeval (mvpolyPolySumDef_78 κ j₀)) h2
  rw [map_add, map_mul, map_mul, polynomial_rings_eq_zero_lem_472 κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (mvpolyPolySumDef_78 κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => h_step_hyp_44198 l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using polynomial_rings_eq_lem_710 κ j₀ hκ 0 _ h4 j₀

end CoreArithmeticNs2216

end PolynomialRingsValuedNs

end Arithmetic2.V.SharpForm
