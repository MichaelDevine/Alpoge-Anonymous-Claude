module
public import Proofs.General.AuxLemmas67
public import Proofs.NumberField.NumberFieldValuationPolyEq5
public import Proofs.NumberField.NumberFieldValuationAlgHomLe
public import Proofs.Valuation.ValuationPolyRingHomLe2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem aux_le_lem_2378 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem aux_le_lem_4162 {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem aux_lt_lem_461 {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := aux_le_lem_4162 hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (aux_le_lem_2378 (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem eq_of_valuation_lem_458 {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm (v.map_add_le le_rfl h.le)
  by_contra hc
  push_neg at hc
  have : v x ≤ max (v (x + y)) (v y) := by
    have e : x = x + y - y := by abel
    calc v x = v (x + y - y) := by rw [← e]
      _ ≤ max (v (x + y)) (v y) := v.map_sub _ _
  rcases le_max_iff.1 this with h' | h'
  · exact absurd h' (not_le.2 hc)
  · exact absurd h' (not_le.2 h)
end Val

variable {L : Type} [Field L] [NumberField L]

theorem aux_ne_zero_lem_513 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem aux_lt_lem_1058 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem aux_iff_lem_29 {w : aux_sym_7730 L} {q : ℕ} {N : ℤ} {y : L} : aux_sym_10637 w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold aux_sym_10637
  rw [map_zpow₀]

theorem aux_sym_10637.mul {w : aux_sym_7730 L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : aux_sym_10637 w q N x) (hy : aux_sym_10637 w q M y) :
    aux_sym_10637 w q (N + M) (x * y) := by
  rw [aux_iff_lem_29] at *
  rw [map_mul, zpow_add₀ (aux_ne_zero_lem_513 hq)]
  exact mul_le_mul' hx hy

theorem aux_sym_10637.add {w : aux_sym_7730 L} {q : ℕ} {N : ℤ} {x y : L} (hx : aux_sym_10637 w q N x) (hy : aux_sym_10637 w q N y) :
    aux_sym_10637 w q N (x + y) := by
  rw [aux_iff_lem_29] at *
  exact (w.valuation L).map_add_le hx hy

theorem aux_sym_10637.aux_sym_191 {w : aux_sym_7730 L} {q : ℕ} {N : ℤ} {x : L} (hx : aux_sym_10637 w q N x) : aux_sym_10637 w q N (-x) := by
  rw [aux_iff_lem_29] at *
  rwa [Valuation.map_neg]

theorem aux_sym_10637.aux_sym_60 {w : aux_sym_7730 L} {q : ℕ} {N : ℤ} {x y : L} (hx : aux_sym_10637 w q N x) (hy : aux_sym_10637 w q N y) :
    aux_sym_10637 w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.aux_sym_191

theorem aux_sym_10637.mono {w : aux_sym_7730 L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : aux_sym_10637 w q N x) :
    aux_sym_10637 w q M x := by
  rw [aux_iff_lem_29] at *
  exact hx.trans (aux_le_lem_4162 (aux_ne_zero_lem_513 hq) (aux_lt_lem_1058 hq).le h)

theorem aux_sym_10637.aux_sym_39 {w : aux_sym_7730 L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, aux_sym_10637 w q N (f i)) :
    aux_sym_10637 w q N (∑ i ∈ s, f i) := by
  rw [aux_iff_lem_29]
  exact (w.valuation L).map_sum_le fun i hi => aux_iff_lem_29.1 (h i hi)

theorem aux_lem_9442 {w : aux_sym_7730 L} {q : ℕ} (N : ℤ) : aux_sym_10637 w q N 0 := by
  rw [aux_iff_lem_29, Valuation.map_zero]
  exact zero_le'

theorem aux_iff_lem_68 {w : aux_sym_7730 L} {q : ℕ} {y : L} : aux_sym_10637 w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [aux_iff_lem_29, zpow_zero]

theorem aux_sym_10637.map {w : aux_sym_7730 L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : AuxNs5301 w γ) {y : L} :
    aux_sym_10637 w q N (γ y) ↔ aux_sym_10637 w q N y := by
  rw [aux_iff_lem_29, aux_iff_lem_29, hγ]

theorem aux_eq_lem_1291 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : aux_sym_10637 w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  eq_of_valuation_lem_458 _ ((aux_iff_lem_29.1 hy).trans_lt
    ((aux_lt_lem_461 (aux_ne_zero_lem_513 hq) (aux_lt_lem_1058 hq) hMN).trans_le hx))

theorem aux_le_lem_10319 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊aux_sym_7136 w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := aux_ne_zero_lem_513 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have aux_sym_5417 : WithZero.log u < 0 := by
    have := aux_lt_lem_1058 hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have h_step_28452 : (0 : ℝ) < (aux_sym_61 w (q : L) : ℝ) := by
    unfold aux_sym_61
    exact_mod_cast neg_pos.2 aux_sym_5417
  have hfl : (⌊aux_sym_7136 w q y⌋ : ℝ) * (aux_sym_61 w (q : L) : ℝ) ≤ (aux_sym_61 w y : ℝ) := by
    have := Int.floor_le (aux_sym_7136 w q y)
    unfold aux_sym_7136 at this
    exact (le_div_iff₀ h_step_28452).1 this
  have hint : ⌊aux_sym_7136 w q y⌋ * aux_sym_61 w (q : L) ≤ aux_sym_61 w y := by exact_mod_cast hfl
  unfold aux_sym_61 at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊aux_sym_7136 w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem aeval_eq_of_poly_alg_hom_lem_2 (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem eq_of_alg_hom_lem_20 (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem eq_of_poly_alg_hom_lem_4 {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [aeval_eq_of_poly_alg_hom_lem_2, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section AuxNs4126
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : AuxNs2220 ℚ η ζ}
  (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E)

def AuxNs2220.AuxNs4126.auxDef_3160 (a₀ : A) : AuxNs473 L A :=
  ⟨S.Θ, S.inj.1, fun γ a => eq_of_poly_alg_hom_lem_4 _ _ S.aux_sym_9828.1 γ a, a₀⟩

def AuxNs2220.AuxNs4126.auxDef_11414 (i : ζ) (σ₀ : E i) : AuxNs473 L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => eq_of_poly_alg_hom_lem_4 _ _ (S.aux_sym_9828.2 i) γ σ, σ₀⟩

theorem AuxNs2220.AuxNs4126.aeval_eq_lem_53 (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.aux_sym_5344 i) := by
  rw [← S.aux_sym_5344 i a, aeval_def]

theorem AuxNs2220.AuxNs4126.eq_of_alg_hom_lem_143 {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.aeval_eq_lem_53, S.aeval_eq_lem_53, ← h, aeval_eq_of_poly_alg_hom_lem_2]

theorem AuxNs2220.AuxNs4126.aux_lem_24303 {w : aux_sym_7730 L} {a₀ a : A} (h : (S.auxDef_3160 a₀).aux_sym_7087 w a) (i : ζ) :
    (S.auxDef_11414 i (S.s i a₀)).aux_sym_7087 w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.eq_of_alg_hom_lem_143 hΘ i).symm⟩
end AuxNs4126

theorem aux_le_lem_7096 (w : aux_sym_7730 L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply aux_le_lem_2378 hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem card_prod_le_of_finset_lem_6 (w : aux_sym_7730 L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem aux_sym_10637.aux_lem_227 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : aux_sym_10637 w q 0 x) (h : aux_sym_10637 w q N (x - 1))
    (k : ℕ) : aux_sym_10637 w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : aux_sym_10637 w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply aux_sym_10637.aux_sym_39
    intro i _
    rw [aux_iff_lem_68] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem aux_le_lem_3753 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : aux_sym_10637 w q N y) :
    N ≤ ⌊aux_sym_7136 w q y⌋ := by
  rw [aux_iff_lem_29] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := aux_ne_zero_lem_513 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have aux_sym_5417 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (aux_lt_lem_1058 hq)
  have h_step_28452 : (0 : ℝ) < (aux_sym_61 w (q : L) : ℝ) := by
    unfold aux_sym_61
    exact_mod_cast neg_pos.2 aux_sym_5417
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * aux_sym_61 w (q : L) ≤ aux_sym_61 w y := by
    unfold aux_sym_61
    linarith
  apply Int.le_floor.2
  unfold aux_sym_7136
  rw [le_div_iff₀ h_step_28452]
  exact_mod_cast hint

theorem aux_sym_2427.aux_lem_15647 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : aux_sym_2427 L η ζ A E) (w : aux_sym_7730 L)
    (h_step_7003 : ∀ i σ, w.valuation L (T.aux_sym_5344 i σ) ≤ 1) (h_step_20194 : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (h_step_17688 : ∀ j a, w.valuation L (T.aux_sym_6666 j a) ≤ 1)
    (h_step_48919 : w.valuation L T.aux_sym_8261 ≤ 1) : ∀ t ∈ T.aux_sym_4531, w.valuation L t ≤ 1 := by
  have h_step_8998 : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.aux_sym_9907 i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold aux_sym_2427.aux_sym_9907
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (coeff_prod_le_of_finset_lem_3 (w.valuation L) _ _ (fun σ' => h_step_7003 i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact h_step_48919
  · exact coeff_prod_le_of_finset_lem_3 (w.valuation L) _ _ (h_step_7003 i) k
  · exact h_step_8998 i _ (h_step_20194 i) k
  · exact h_step_8998 i _ (fun σ => by simpa using hz i σ) k
  · exact coeff_prod_le_of_finset_lem_3 (w.valuation L) _ _ (h_step_17688 j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (h_step_17688 j a) _)

theorem aux_eq_lem_5634 (z : ℤ) : Height.logHeight₁ (z : ℚ) = aux_sym_17 z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, aux_sym_17]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := aux_eq_lem_5634 (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, aux_sym_17, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem coeff_le_of_poly_lem_16 {a : ℚ[X]} {h : ℝ} (ha : aux_sym_4554 a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, h_step_14570, hz⟩ := ha
  obtain ⟨z, aux_sym_6646, aux_sym_2101⟩ := hz k
  rw [aux_sym_6646, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = aux_sym_17 z + Real.log M := by rw [Height.logHeight₁_inv, aux_eq_lem_5634, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def auxDef_1093 (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem ne_zero_of_finset_lem_15 {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : auxDef_1093 s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem eq_of_prime_finset_lem_6 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (auxDef_1093 s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have aux_sym_1270 : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have aux_sym_10975 : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a aux_sym_10975).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from ne_zero_of_finset_lem_15 (fun q hq => (hs q (aux_sym_1270 hq)).ne_zero) n),
        hz, ih aux_sym_1270]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a aux_sym_10975⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [auxDef_1093, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem log_sum_le_of_finset_lem_10 {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (auxDef_1093 s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold auxDef_1093
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have aux_sym_5406 : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self _ _))
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
      · rw [hm, zpow_natCast, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
      · rw [hm, zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
    calc Height.logHeight₁ ((a : ℚ) ^ n a * ∏ q ∈ t, (q : ℚ) ^ n q)
        ≤ Height.logHeight₁ ((a : ℚ) ^ n a) + Height.logHeight₁ (∏ q ∈ t, (q : ℚ) ^ n q) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ _ := by
          rw [aux_sym_5406]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def auxDef_13810 (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def auxDef_11393 (δ B : ℕ) : ℕ := δ * auxDef_13810 δ B + 2 * B + δ + 2

def auxDef_4294 (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem aux_le_lem_7626 (δ B : ℕ) : auxDef_11393 δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold auxDef_11393 auxDef_13810
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have aux_sym_10106 : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section auxDef_7741
variable [IsGalois ℚ L]

def polyCardAevalDef {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact aux_lem_9442 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).aux_sym_191⟩

def polyAevalDef_23 {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q : ℕ) (σ σ' : ι) : polyCardAevalDef Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem aux_lem_5898 {w : aux_sym_7730 L} {q : ℕ} (B : ℕ) : aux_sym_10637 w q (B : ℤ) ((q : L) ^ B) := by
  rw [aux_iff_lem_29, map_pow, zpow_natCast]

theorem poly_card_le_of_alg_hom_lem (h_step_7988 : galoisNumberFieldPolyDef) (h_step_37007 : auxDef_5240) {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.aux_sym_5701 w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, auxDef_11916 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ aux_sym_10637 w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, h_step_26373, h_step_42048, h_step_46095⟩ := h_step_7988 L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := aux_ne_zero_lem_513 hq
  have hu1 : w.valuation L (q : L) < 1 := aux_lt_lem_1058 hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → polyCardAevalDef Φ w q →+ L := fun j => polyAevalDef_23 Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : polyCardAevalDef Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have aux_sym_706 : ∀ j g, aux_sym_10637 w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).aux_sym_60 (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ aux_sym_10637 w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have aux_sym_8036 : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, aux_sym_8036⟩
    have aux_sym_1515 : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ polyCardAevalDef Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [aux_sym_1515]
      have := (aux_lem_5898 (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ aux_sym_10637 w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [aux_sym_1515, aux_sym_1515, ← mul_sub]
    intro aux_sym_1561
    rw [aux_iff_lem_29, map_mul] at aux_sym_1561
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ aux_sym_8036
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := aux_lt_lem_461 hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (aux_sym_1561.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := h_step_37007 L (polyCardAevalDef Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, h_step_26373, h_step_42048⟩ (C + 1)
    hq aux_sym_706 hfC
  let x : polyCardAevalDef Φ w q := ⟨a₀, h_step_26373, h_step_42048⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij aux_sym_1561 => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine aux_sym_1561.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := h_step_46095 i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have h_step_41736 : aux_sym_10637 w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (aux_lem_5898 (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).aux_sym_60 (g.2.2 _))
    rw [heq, aux_eq_lem_1291 hq (M := (C : ℤ)) (by push_cast; omega) _ h_step_41736]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem poly_card_lt_lem (h_step_45705 : galoisNumberFieldPolyDef_3) {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.aux_sym_7087 w i → aux_sym_10637 w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.aux_sym_7087 w i → aux_sym_10637 w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, aux_sym_8921, ha₀⟩ := h_step_45705 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have aux_sym_1515 : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have aux_sym_1386 : aux_sym_10637 w q 1 ((q : L) ^ (B + 1)) := (aux_lem_5898 (B + 1)).mono hq (by omega)
  have aux_sym_2439 : aux_sym_10637 w q 0 ((q : L) ^ (B + 1)) := (aux_lem_5898 (B + 1)).mono hq (by omega)
  have aux_sym_3753 : aux_sym_10637 w q 0 (1 : L) := aux_iff_lem_68.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt aux_sym_8921 (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [aux_sym_1515]
    by_cases hi : Φ.aux_sym_7087 w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add aux_sym_3753).add aux_sym_2439
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add aux_sym_2439
  · rw [aux_sym_1515, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add aux_sym_1386
  · rw [aux_sym_1515, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end auxDef_7741

section Approx
variable [IsGalois ℚ L]

theorem poly_log_ne_zero_of_alg_hom_lem (h_step_7988 : galoisNumberFieldPolyDef) (h_step_37007 : auxDef_5240) (h_step_35960 : numberFieldPolyLogDef) {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι)
    (Ps : Finset ℕ) (w : ℕ → aux_sym_7730 L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.aux_sym_5701 (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, auxDef_11916 (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      aux_sym_4554 b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, aux_sym_10637 (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ aux_sym_10637 (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    poly_card_le_of_alg_hom_lem h_step_7988 h_step_37007 Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, aux_sym_8921, h_step_42719, happ, aux_sym_8036, hinj⟩ := h_step_35960 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, aux_sym_8921, h_step_42719, aux_sym_8036, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have h_step_40289 : ∀ i, aux_sym_10637 (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, h_step_16059, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij aux_sym_1561 => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((h_step_40289 i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, aux_iff_lem_29] at aux_sym_1561
    exact AuxNs270.le_of_valuation_lem_250 _ (aux_iff_lem_29.1 ((h_step_40289 i).aux_sym_60 (h_step_40289 j)))
      (fun h' => h_step_16059 i j hij (aux_iff_lem_29.2 h')) aux_sym_1561
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, aux_eq_lem_1291 hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((h_step_40289 Φ.i₀).aux_sym_60 (h_step_40289 i))]
    exact hbase i hi

theorem poly_log_ne_zero_of_finset_lem (h_step_45705 : galoisNumberFieldPolyDef_3) (h_step_35960 : numberFieldPolyLogDef) {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι)
    (Ps : Finset ℕ) (w : ℕ → aux_sym_7730 L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.aux_sym_5701 (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      aux_sym_4554 b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.aux_sym_7087 (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.aux_sym_7087 (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => poly_card_lt_lem h_step_45705 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, aux_sym_8921, h_step_42719, happ, aux_sym_8036, -⟩ := h_step_35960 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, aux_sym_8921, h_step_42719, aux_sym_8036, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have h_step_40289 : aux_sym_10637 (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, h_step_42453, h_step_54295⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, aux_eq_lem_1291 hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((h_step_42453 i hi).add (h_step_40289.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, aux_eq_lem_1291 hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((h_step_54295 i hi).add h_step_40289), map_pow]

theorem poly_log_lt_of_finset_lem (h_step_45705 : galoisNumberFieldPolyDef_3) (h_step_35960 : numberFieldPolyLogDef) {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι)
    (Ps : Finset ℕ) (w : ℕ → aux_sym_7730 L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.aux_sym_5701 (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      aux_sym_4554 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, aux_sym_10637 (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.aux_sym_7087 (w q) i → aux_sym_10637 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.aux_sym_7087 (w q) i → aux_sym_10637 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => h_step_45705 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have aux_sym_3753 : ∀ q, aux_sym_10637 (w q) q 0 (1 : L) := fun q => aux_iff_lem_68.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, aux_sym_10637 (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.aux_sym_7087 (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (aux_sym_3753 q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, aux_sym_8921, h_step_42719, happ, -, -⟩ := h_step_35960 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, aux_sym_8921, h_step_42719, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have h_step_40289 : aux_sym_10637 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (h_step_40289.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact h_step_40289.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact h_step_40289.add (((ha q hq).2 i).2 hi)
end Approx

end aux_sym_5167.aux_sym_10678.Loc
