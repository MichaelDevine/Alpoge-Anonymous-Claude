module
public import Proofs.Derivation.DerivationMvpolyPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial

namespace AuxNs732

variable {Ω : Type} [Field Ω] {c : ℕ}

def sumDef_205 (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j

lemma aux_lem_14003 (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    sumDef_205 ρ (a + b) = sumDef_205 ρ a + sumDef_205 ρ b := by
  simp [sumDef_205, add_mul, Finset.sum_add_distrib]

lemma aux_eq_lem_7716 (ρ : Fin c → Ω) (j : Fin c) : sumDef_205 ρ (Finsupp.single j 1) = ρ j := by
  simp [sumDef_205, Finsupp.single_apply]

lemma aux_lem_17237 (ρ : Fin c → Ω) : sumDef_205 ρ 0 = 0 := by simp [sumDef_205]

def aux_decl_96 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (sumDef_205 ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma eq_of_derivation_lem_598 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    aux_decl_96 D ρ (monomial α x) = monomial α (D x + sumDef_205 ρ α * x) := by
  simp [aux_decl_96, MvPolynomial.monomial]

lemma eq_of_derivation_lem_476 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    aux_decl_96 D ρ (C x) = C (D x) := by
  rw [C_apply, eq_of_derivation_lem_598, aux_lem_17237, zero_mul, add_zero, ← C_apply]

lemma mvpoly_eq_zero_of_derivation_lem [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    aux_decl_96 D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, eq_of_derivation_lem_598, Derivation.map_one_eq_zero, aux_lem_17237]
  simp

lemma eq_of_derivation_mvpoly_lem_17 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    aux_decl_96 D ρ (f * g) = f * aux_decl_96 D ρ g + g * aux_decl_96 D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, eq_of_derivation_lem_598, eq_of_derivation_lem_598, eq_of_derivation_lem_598,
        monomial_mul_monomial, monomial_mul_monomial,
        add_comm b a, ← map_add, aux_lem_14003, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring

lemma sum_prod_eq_of_derivation_lem_3 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    aux_decl_96 D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, aux_decl_96 D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_zero_of_derivation_lem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, eq_of_derivation_mvpoly_lem_17, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma coeff_eq_lem_10 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (aux_decl_96 D ρ f).coeff α = D (f.coeff α) + sumDef_205 ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [eq_of_derivation_lem_598, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring

def mvpolySumDef_36 {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j

lemma aux_eq_lem_1133 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (mvpolySumDef_36 b₀ b) = mvpolySumDef_36 (f b₀) (fun j => f (b j)) := by
  simp [mvpolySumDef_36]

lemma eq_of_derivation_lem_444 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    aux_decl_96 D ρ (mvpolySumDef_36 b₀ b) = mvpolySumDef_36 (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [mvpolySumDef_36, map_add, map_sum, C_mul_X_eq_monomial, eq_of_derivation_lem_598, aux_eq_lem_7716, eq_of_derivation_lem_476]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]

lemma aux_lem_981 (b₀ e₀ h_step_31255 t : Ω) (b e b' : Fin c → Ω) :
    mvpolySumDef_36 b₀ b + C t * mvpolySumDef_36 e₀ e - mvpolySumDef_36 h_step_31255 b' =
      mvpolySumDef_36 (b₀ + t * e₀ - h_step_31255) (fun j => b j + t * e j - b' j) := by
  simp only [mvpolySumDef_36, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring


section Valued

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

lemma aux_lt_lem_1337 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb

lemma local_ring_iff_lem_11 (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

variable {O} {N : ℕ} (𝒲 : AuxNs175 O N)

open Classical in
def auxDef_7970 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : AuxNs175 O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0

lemma aux_eq_lem_11198 {y : Ω} (hy : y ∈ 𝒲.H) : (auxDef_7970 𝒲 y : Ω) = 𝒲.ch y := by
  unfold auxDef_7970
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h

def localRingDef_3 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : AuxNs175 O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (auxDef_7970 𝒲 y)

lemma aux_ne_zero_lem_1141 {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)

lemma aux_lem_22324 {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ localRingDef_3 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (local_ring_iff_lem_11 O _).1 ?_⟩
  rwa [aux_eq_lem_11198 𝒲 hH]

lemma aux_eq_lem_13205 {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ localRingDef_3 𝒲 (y * y') = localRingDef_3 𝒲 y + localRingDef_3 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (auxDef_7970 𝒲 (y * y') - auxDef_7970 𝒲 y - auxDef_7970 𝒲 y') = 0 := by
    refine (local_ring_iff_lem_11 O _).1 ?_
    simpa [aux_eq_lem_11198 𝒲 hm, aux_eq_lem_11198 𝒲 hy, aux_eq_lem_11198 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold localRingDef_3
  linear_combination h0

lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ localRingDef_3 𝒲 1 = 0 := aux_lem_22324 𝒲 (map_one _)

lemma aux_eq_zero_lem_62 : (-1 : Ω) ∈ 𝒲.H ∧ localRingDef_3 𝒲 (-1) = 0 :=
  aux_lem_22324 𝒲 (by rw [Valuation.map_neg, map_one])

lemma aux_eq_lem_6363 {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ localRingDef_3 𝒲 y⁻¹ = -localRingDef_3 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (aux_eq_lem_13205 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (aux_ne_zero_lem_1141 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h

lemma aux_eq_lem_9328 {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ localRingDef_3 𝒲 (y ^ k) = k * localRingDef_3 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := aux_eq_lem_13205 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring

lemma sum_prod_eq_of_finset_lem_15 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ localRingDef_3 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, localRingDef_3 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := aux_eq_lem_13205 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩

lemma aux_lt_lem_992 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact aux_lt_lem_1337 O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact aux_lt_lem_1337 O hle (𝒲.unit b heq).2

lemma lt_of_local_ring_lem {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = localRingDef_3 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← aux_eq_lem_11198 𝒲 hH]
    refine (local_ring_iff_lem_11 O (T - auxDef_7970 𝒲 b)).2 ?_
    rw [map_sub, hT, localRingDef_3, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (aux_lt_lem_1337 O ((O.valuation_le_one_iff b).2 hb) h1)
    (aux_lt_lem_992 𝒲 hb hH)

end Valued

section h_step_52629

variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)

lemma aux_eq_lem_310 {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma aux_eq_lem_7247 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

lemma aux_eq_lem_6416 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, aux_eq_lem_310 D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma sum_prod_eq_of_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      aux_eq_lem_310 D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']

end h_step_52629

section aux_sym_5890

variable {K : Type} [Field K] {c : ℕ}

lemma aeval_eq_lem_11 (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (mvpolySumDef_36 b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [mvpolySumDef_36]

lemma sum_lem_224 {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, mvpolySumDef_36 0 (a l) = mvpolySumDef_36 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [mvpolySumDef_36, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def mvpolyFinsetSumDef_11 (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j

lemma aeval_eq_zero_lem_32 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (mvpolyFinsetSumDef_11 κ j₀) (mvpolySumDef_36 1 κ) = 0 := by
  rw [mvpolySumDef_36, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (mvpolyFinsetSumDef_11 κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [mvpolyFinsetSumDef_11, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [mvpolyFinsetSumDef_11, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC

lemma eq_of_aeval_lem_2 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (mvpolyFinsetSumDef_11 κ j₀) (mvpolySumDef_36 b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_lem_11, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (mvpolyFinsetSumDef_11 κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [mvpolyFinsetSumDef_11, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [mvpolyFinsetSumDef_11, ← add_assoc] using h1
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
  have aux_sym_4074 : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, aux_sym_4074, hb₀] at h1
  field_simp at h1
  linear_combination h1

lemma sum_eq_zero_of_mvpoly_finset_lem {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = mvpolySumDef_36 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = mvpolySumDef_36 b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, mvpolySumDef_36 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have h_step_47151 : mvpolySumDef_36 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [aeval_eq_lem_11, map_zero] at this
    simp at this
  have h_step_39044 : ∀ l ∉ S, aeval (mvpolyFinsetSumDef_11 κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (eq_of_aeval_lem_2 κ j₀ hκ b₀ b h)
  have h_step_23698 : ∀ l ∉ S, L l ≠ 0 := fun l hl h => h_step_39044 l hl (by rw [h, map_zero])
  set m := S.card
  have aux_sym_8200 : ∏ k, L k = mvpolySumDef_36 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | aux_sym_8036
  · simp [hS0]
  have aux_sym_5406 : mvpolySumDef_36 1 κ ^ m = mvpolySumDef_36 1 κ ^ (m - 1) * mvpolySumDef_36 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 aux_sym_8036)]
  have h_step_1283 : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = mvpolySumDef_36 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ h_step_47151
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, aux_sym_8200, aux_sym_5406] at h1
    rw [h1]
    ring
  have h_step_24483 : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = mvpolySumDef_36 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (h_step_23698 l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), aux_sym_8200, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, mvpolySumDef_36 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = mvpolySumDef_36 1 κ ^ (m - 1) *
      (mvpolySumDef_36 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        mvpolySumDef_36 1 κ * ∑ l ∈ Sᶜ, mvpolySumDef_36 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, mvpolySumDef_36 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, mvpolySumDef_36 0 (a l) * (mvpolySumDef_36 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [h_step_1283 l hl]
    have e2 : ∑ l ∈ Sᶜ, mvpolySumDef_36 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, mvpolySumDef_36 0 (a l) * (mvpolySumDef_36 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [h_step_24483 l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← sum_lem_224, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [aux_sym_5406]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ h_step_47151)
  have h3 := congrArg (aeval (mvpolyFinsetSumDef_11 κ j₀)) h2
  rw [map_add, map_mul, map_mul, aeval_eq_zero_lem_32 κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (mvpolyFinsetSumDef_11 κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => h_step_39044 l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using eq_of_aeval_lem_2 κ j₀ hκ 0 _ h4 j₀

end aux_sym_5890

end AuxNs732

end aux_sym_5167.V.AuxNs1303
