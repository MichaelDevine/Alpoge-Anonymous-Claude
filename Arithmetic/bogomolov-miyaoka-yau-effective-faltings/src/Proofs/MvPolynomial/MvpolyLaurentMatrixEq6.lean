import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent
import Proofs.MvPolynomial.MvpolyPolyLaurentEq4
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq2

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs17

open aux_sym_5167.aux_sym_7962.AuxNs1513 aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs

variable {R : Type} [CommRing R]

private lemma laurent_alg_hom_eq_lem_28 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma le_of_laurent_lem_2 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma aeval_le_lem_8 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, laurent_alg_hom_eq_lem_28]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


def aux_sym_8476 : AuxNs781 R →ₐ[R] AuxNs781 R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma aux_eq_lem_6487 (m : Fin 3 →₀ ℕ) (c : R) :
    aux_sym_8476 (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [aux_sym_8476, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma coeff_finsupp_eq_lem_4 (F : AuxNs781 R) (i k : ℕ) :
    coeffSumDef_6 F i k = (aux_sym_8476 F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, aux_eq_lem_6487, coeff_sum, coeff_monomial, coeffSumDef_6]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma aux_eq_lem_8073 (F F' : AuxNs781 R) (i k : ℕ) : coeffSumDef_6 (F + F') i k = coeffSumDef_6 F i k + coeffSumDef_6 F' i k := by
  simp [coeff_finsupp_eq_lem_4]

lemma aux_eq_lem_16086 (F F' : AuxNs781 R) (i k : ℕ) : coeffSumDef_6 (F - F') i k = coeffSumDef_6 F i k - coeffSumDef_6 F' i k := by
  simp [coeff_finsupp_eq_lem_4]

lemma aux_eq_lem_11516 (a : R) (F : AuxNs781 R) (i k : ℕ) : coeffSumDef_6 (C a * F) i k = a * coeffSumDef_6 F i k := by
  simp [coeff_finsupp_eq_lem_4]

lemma sum_eq_of_finset_lem_53 {ι : Type} (s : Finset ι) (F : ι → AuxNs781 R) (i k : ℕ) :
    coeffSumDef_6 (∑ x ∈ s, F x) i k = ∑ x ∈ s, coeffSumDef_6 (F x) i k := by
  simp [coeff_finsupp_eq_lem_4, coeff_sum]

lemma mvpoly_le_lem_258 (p : ℕ) (F : AuxNs781 R) (i k : ℕ) :
    coeffSumDef_6 (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then coeffSumDef_6 F (i - p) k else 0 := by
  rw [coeff_finsupp_eq_lem_4, map_mul, map_pow, aux_sym_8476, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, coeff_finsupp_eq_lem_4]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma aux_eq_zero_lem_977 {H : AuxNs781 R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : coeffSumDef_6 H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma mvpoly_lt_lem_8 {F : AuxNs781 R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma aeval_eq_zero_of_laurent_lem {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma lt_of_laurent_lem_2 [Nontrivial R] {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := aeval_eq_zero_of_laurent_lem hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma aux_lem_15611 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (hδ : 0 < δ)
    (A : AuxNs781 R) : ∃ aux_sym_2105 : AuxNs781 R, degreeOf 2 aux_sym_2105 < δ ∧ aeval X aux_sym_2105 = aeval X A := by
  obtain ⟨Q, aux_sym_2105, -, aux_sym_8921, hA⟩ := AuxNs3344.AuxNs41.MvpolyPolyNs55.aux_lem_21029 hδ hP.1 hP.2.2.1
    (aux_sym_301 (F := A) le_rfl)
  refine ⟨aux_sym_2105, aux_sym_8921, ?_⟩
  rw [← aeval_eq_lem_106 hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    aeval_eq_zero_of_laurent_lem hP, zero_mul, zero_add]

lemma aeval_lt_of_laurent_lem {δ n : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X)
    (hδ : 0 < δ) {H : AuxNs781 R} (hH : H.IsHomogeneous n) :
    ∃ H0 : AuxNs781 R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, h_step_8519, aux_sym_8921, hA⟩ := AuxNs3344.AuxNs41.MvpolyPolyNs55.aux_lem_21029 hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, h_step_8519, aux_sym_8921, ?_⟩
  rw [hA, map_add, map_mul, aeval_eq_zero_of_laurent_lem hP, zero_mul, zero_add]

lemma eq_zero_of_laurent_alg_hom_lem {D : Type} [CommRing D] [IsDomain D] (hK : auxDef_277) {δ : ℕ}
    {G : AuxNs781 D} {X : Fin 3 → D⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {F : AuxNs781 D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range) {H : AuxNs781 D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_step_27819 : j ≤ M) : coeffSumDef_6 F (M - j) k = 0 := by
  have hδ := lt_of_laurent_lem_2 hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨aux_sym_2105, h_step_48951, h_step_37854⟩ := aux_lem_15611 hP hδ A
  obtain ⟨H0, h_step_8519, h_step_45157, h_step_51178⟩ := aeval_lt_of_laurent_lem hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * aux_sym_2105 - MvPolynomial.X 0 ^ M * H0 with h_step_8332
  have hΦ : aeval X Φ = 0 := by
    simp only [h_step_8332, map_sub, map_mul, map_pow, aeval_X, h_step_37854, h_step_51178, ← h, ← hb]
    ring
  have aux_sym_8921 : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (mvpoly_lt_lem_8 hF _) (mvpoly_lt_lem_8 h_step_48951 _))) (mvpoly_lt_lem_8 h_step_45157 _))
  have := eq_zero_of_laurent_aeval_lem hK hP aux_sym_8921 hΦ (M - j + n) k
  rw [h_step_8332, aux_eq_lem_16086, aux_eq_lem_16086, mvpoly_le_lem_258, mvpoly_le_lem_258, mvpoly_le_lem_258,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [aux_eq_zero_lem_977 h_step_8519 (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma le_of_laurent_lem_3 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma le_of_laurent_lem {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_eq_zero_lem_28 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : AuxNs781 R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have h_step_26621 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := le_of_laurent_lem_2 (le_of_laurent_lem hP) (n + 1)
    have h2 := aeval_le_lem_8 (le_of_laurent_lem_3 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h_step_26621)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def laurentAevalDef_2 (X : Fin 3 → D⸨X⸩) (E : ℕ → AuxNs781 D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma aeval_eq_of_laurent_lem {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → AuxNs781 D)
    (n : ℕ) : laurentAevalDef_2 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [laurentAevalDef_2, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma coeff_eq_of_laurent_lem_6 {δ : ℕ} {G : AuxNs781 D} {X : Fin 3 → D⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X)
    {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (n m : ℕ) :
    (laurentAevalDef_2 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [laurentAevalDef_2, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_eq_zero_lem_28 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma laurent_alg_hom_mem_lem_2 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (n : ℕ) :
    laurentAevalDef_2 X E n * X 2 ^ (n + 1) ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : laurentAevalDef_2 X E n * X 2 ^ (n + 1) = w := by
    rw [laurentAevalDef_2, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem sum_eq_zero_of_laurent_coeff_lem (hB : AuxNs1996) (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 D} {X : Fin 3 → D⸨X⸩}
    (hP : laurentCoeffFinsuppDef δ G X) {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ aux_decl_46 X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • auxDef_10865 δ E n) = 0 := by
  have hδ := lt_of_laurent_lem_2 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : AuxNs19 X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, h_step_18367⟩, ⟨N', H', h_step_47210, h_step_10520⟩⟩ :=
    (AuxNs3344.AuxNs41.MvpolyPowerSeriesNs2.aux_iff_lem_7 (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have h_step_25519 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * laurentAevalDef_2 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have h_step_8023 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← aeval_eq_of_laurent_lem hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := h_step_25519 n hn; omega, pow_add]
    ring
  have h_step_16388 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_mul, sub_zero,
      coeff_eq_of_laurent_lem_6 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with aux_sym_6589
  have aux_sym_10642 : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [aux_sym_6589, HahnSeries.coeff_sub, hc, h_step_16388, sub_self]
  have h_step_4508 : ∀ i, X i ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
    rw [aux_sym_6589, sub_mul, h_step_8023]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, h_step_18367]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (h_step_4508 0) _)
  have h_step_27208 : v * X 2 ^ L ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
    rw [aux_sym_6589, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, h_step_10520]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (h_step_4508 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := h_step_25519 n hn; omega, pow_add,
        ← mul_assoc (laurentAevalDef_2 X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (laurent_alg_hom_mem_lem_2 hs hE n) (Subalgebra.pow_mem _ (h_step_4508 2) _))
  obtain ⟨h_step_13698, ⟨u, hu, h_step_8547⟩, ⟨w, hw, h_step_48818⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at h_step_8547 h_step_48818
  have h_step_36671 := AuxNs3344.AuxNs41.MvpolyPolyNs3.aeval_mem_of_laurent_coeff_lem hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, h_step_8547⟩ ⟨w, hw, h_step_48818⟩ ⟨t, ht, het⟩ aux_sym_10642 hvs h_step_27208
  have h_step_33338 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : AuxNs781 D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (mvpoly_lt_lem_8 (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← h_step_8023, aux_sym_6589]; ring
  have h_step_17180 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_step_316 : j ≤ L) =>
    eq_zero_of_laurent_alg_hom_lem hK hP h_step_33338 (Subalgebra.neg_mem _ h_step_36671) hH h_step_18367 hsum hj hjk h_step_316
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := aux_sym_1882 δ ι
  have hmem := (aux_sym_1882 δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : coeffSumDef_6 F (L - (aux_sym_1882 δ ι).1.2) (aux_sym_1882 δ ι).1.1 =
      ∑ n ∈ c.support, (c n • auxDef_10865 δ E n) ι := by
    rw [hF, sum_eq_of_finset_lem_53]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := h_step_25519 n hn
    rw [aux_eq_lem_11516, mvpoly_le_lem_258, Pi.smul_apply, smul_eq_mul, auxDef_10865]
    congr 1
    by_cases hjn : (aux_sym_1882 δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact h_step_17180 hmem.2.1 hmem.2.2 (by omega)

end Domain

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs17
