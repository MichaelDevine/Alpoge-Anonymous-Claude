module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq
public import Proofs.WittSubspace.LocEqCoprime4Part2
public import Proofs.CoreArithmetic.LocCoreArithmeticLe
public import Proofs.CoreArithmetic.LocCoeffProdLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem abelian_heights_le_lem_294 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem abelian_heights_le_lem_488 {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem abelian_heights_lt_lem_48 {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := abelian_heights_le_lem_488 hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (abelian_heights_le_lem_294 (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem abelian_heights_eq_lem_3060 {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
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

theorem val_ne_zero_lem_44 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem val_lt_of_prime_spectrum_ideal_norm_lem_2 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem artin_galois_iff_lem_16 {w : CoreArithmeticInjNs2 L} {q : ℕ} {N : ℤ} {y : L} : ArtinGaloisNs3068 w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold ArtinGaloisNs3068
  rw [map_zpow₀]

theorem ArtinGaloisNs3068.mul {w : CoreArithmeticInjNs2 L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : ArtinGaloisNs3068 w q N x) (hy : ArtinGaloisNs3068 w q M y) :
    ArtinGaloisNs3068 w q (N + M) (x * y) := by
  rw [artin_galois_iff_lem_16] at *
  rw [map_mul, zpow_add₀ (val_ne_zero_lem_44 hq)]
  exact mul_le_mul' hx hy

theorem ArtinGaloisNs3068.add {w : CoreArithmeticInjNs2 L} {q : ℕ} {N : ℤ} {x y : L} (hx : ArtinGaloisNs3068 w q N x) (hy : ArtinGaloisNs3068 w q N y) :
    ArtinGaloisNs3068 w q N (x + y) := by
  rw [artin_galois_iff_lem_16] at *
  exact (w.valuation L).map_add_le hx hy

theorem ArtinGaloisNs3068.mvpoly_poly_eq_lem_14 {w : CoreArithmeticInjNs2 L} {q : ℕ} {N : ℤ} {x : L} (hx : ArtinGaloisNs3068 w q N x) : ArtinGaloisNs3068 w q N (-x) := by
  rw [artin_galois_iff_lem_16] at *
  rwa [Valuation.map_neg]

theorem ArtinGaloisNs3068.core_arithmetic_prop_lem_12 {w : CoreArithmeticInjNs2 L} {q : ℕ} {N : ℤ} {x y : L} (hx : ArtinGaloisNs3068 w q N x) (hy : ArtinGaloisNs3068 w q N y) :
    ArtinGaloisNs3068 w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.mvpoly_poly_eq_lem_14

theorem ArtinGaloisNs3068.mono {w : CoreArithmeticInjNs2 L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : ArtinGaloisNs3068 w q N x) :
    ArtinGaloisNs3068 w q M x := by
  rw [artin_galois_iff_lem_16] at *
  exact hx.trans (abelian_heights_le_lem_488 (val_ne_zero_lem_44 hq) (val_lt_of_prime_spectrum_ideal_norm_lem_2 hq).le h)

theorem ArtinGaloisNs3068.core_arithmetic_prop_lem_8 {w : CoreArithmeticInjNs2 L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, ArtinGaloisNs3068 w q N (f i)) :
    ArtinGaloisNs3068 w q N (∑ i ∈ s, f i) := by
  rw [artin_galois_iff_lem_16]
  exact (w.valuation L).map_sum_le fun i hi => artin_galois_iff_lem_16.1 (h i hi)

theorem val_iff_lem_158 {w : CoreArithmeticInjNs2 L} {q : ℕ} (N : ℤ) : ArtinGaloisNs3068 w q N 0 := by
  rw [artin_galois_iff_lem_16, Valuation.map_zero]
  exact zero_le'

theorem artin_galois_iff_lem_30 {w : CoreArithmeticInjNs2 L} {q : ℕ} {y : L} : ArtinGaloisNs3068 w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [artin_galois_iff_lem_16, zpow_zero]

theorem ArtinGaloisNs3068.map {w : CoreArithmeticInjNs2 L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : WittSubspacePointsNs4 w γ) {y : L} :
    ArtinGaloisNs3068 w q N (γ y) ↔ ArtinGaloisNs3068 w q N y := by
  rw [artin_galois_iff_lem_16, artin_galois_iff_lem_16, hγ]

theorem val_eq_lem_30 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : ArtinGaloisNs3068 w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  abelian_heights_eq_lem_3060 _ ((artin_galois_iff_lem_16.1 hy).trans_lt
    ((abelian_heights_lt_lem_48 (val_ne_zero_lem_44 hq) (val_lt_of_prime_spectrum_ideal_norm_lem_2 hq) hMN).trans_le hx))

theorem val_le_lem_292 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊matrix_linear_eventually_lem_124 w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := val_ne_zero_lem_44 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have diff_on_diff_exists_lem_8 : WithZero.log u < 0 := by
    have := val_lt_of_prime_spectrum_ideal_norm_lem_2 hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have h_eq_hyp_4922 : (0 : ℝ) < (nat_deg_exists_lem w (q : L) : ℝ) := by
    unfold nat_deg_exists_lem
    exact_mod_cast neg_pos.2 diff_on_diff_exists_lem_8
  have hfl : (⌊matrix_linear_eventually_lem_124 w q y⌋ : ℝ) * (nat_deg_exists_lem w (q : L) : ℝ) ≤ (nat_deg_exists_lem w y : ℝ) := by
    have := Int.floor_le (matrix_linear_eventually_lem_124 w q y)
    unfold matrix_linear_eventually_lem_124 at this
    exact (le_div_iff₀ h_eq_hyp_4922).1 this
  have hint : ⌊matrix_linear_eventually_lem_124 w q y⌋ * nat_deg_exists_lem w (q : L) ≤ nat_deg_exists_lem w y := by exact_mod_cast hfl
  unfold nat_deg_exists_lem at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊matrix_linear_eventually_lem_124 w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem poly_eq_lem_48 (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem prod_exists_lem_8 (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem abelian_heights_exists_of_prod_lem_2 {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [poly_eq_lem_48, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section ConvexMeasureNs1308
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : ArtinGaloisNs950 ℚ η ζ}
  (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E)

def ArtinGaloisNs950.ConvexMeasureNs1308.abelianHeightsDef_212 (a₀ : A) : TensorLiouvilleUltraNs L A :=
  ⟨S.Θ, S.inj.1, fun γ a => abelian_heights_exists_of_prod_lem_2 _ _ S.prod_mem_of_submodule_lem_12.1 γ a, a₀⟩

def ArtinGaloisNs950.ConvexMeasureNs1308.abelianHeightsDef_694 (i : ζ) (σ₀ : E i) : TensorLiouvilleUltraNs L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => abelian_heights_exists_of_prod_lem_2 _ _ (S.prod_mem_of_submodule_lem_12.2 i) γ σ, σ₀⟩

theorem ArtinGaloisNs950.ConvexMeasureNs1308.abelian_heights_eq_lem_1078 (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.mvpolyPolyDef_720 i) := by
  rw [← S.mvpolyPolyDef_720 i a, aeval_def]

theorem ArtinGaloisNs950.ConvexMeasureNs1308.abelian_heights_eq_lem_1508 {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.abelian_heights_eq_lem_1078, S.abelian_heights_eq_lem_1078, ← h, poly_eq_lem_48]

theorem ArtinGaloisNs950.ConvexMeasureNs1308.abelian_heights_prop_lem_538 {w : CoreArithmeticInjNs2 L} {a₀ a : A} (h : (S.abelianHeightsDef_212 a₀).MatrixLinearExpansionNs w a) (i : ζ) :
    (S.abelianHeightsDef_694 i (S.s i a₀)).MatrixLinearExpansionNs w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.abelian_heights_eq_lem_1508 hΘ i).symm⟩
end ConvexMeasureNs1308

theorem val_le_lem_196 (w : CoreArithmeticInjNs2 L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply abelian_heights_le_lem_294 hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem card_val_prod_le_lem (w : CoreArithmeticInjNs2 L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem ArtinGaloisNs3068.core_arithmetic_prop_lem_24 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : ArtinGaloisNs3068 w q 0 x) (h : ArtinGaloisNs3068 w q N (x - 1))
    (k : ℕ) : ArtinGaloisNs3068 w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : ArtinGaloisNs3068 w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply ArtinGaloisNs3068.core_arithmetic_prop_lem_8
    intro i _
    rw [artin_galois_iff_lem_30] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem abelian_heights_le_lem_456 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : ArtinGaloisNs3068 w q N y) :
    N ≤ ⌊matrix_linear_eventually_lem_124 w q y⌋ := by
  rw [artin_galois_iff_lem_16] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := val_ne_zero_lem_44 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have diff_on_diff_exists_lem_8 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (val_lt_of_prime_spectrum_ideal_norm_lem_2 hq)
  have h_eq_hyp_4922 : (0 : ℝ) < (nat_deg_exists_lem w (q : L) : ℝ) := by
    unfold nat_deg_exists_lem
    exact_mod_cast neg_pos.2 diff_on_diff_exists_lem_8
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * nat_deg_exists_lem w (q : L) ≤ nat_deg_exists_lem w y := by
    unfold nat_deg_exists_lem
    linarith
  apply Int.le_floor.2
  unfold matrix_linear_eventually_lem_124
  rw [le_div_iff₀ h_eq_hyp_4922]
  exact_mod_cast hint

theorem AbelianHeightsNs136.val_le_lem_138 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : AbelianHeightsNs136 L η ζ A E) (w : CoreArithmeticInjNs2 L)
    (h_step_hyp_7972 : ∀ i σ, w.valuation L (T.mvpolyPolyDef_720 i σ) ≤ 1) (h_val_hyp_120 : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (h_step_hyp_19990 : ∀ j a, w.valuation L (T.polynomialRingsDef_766 j a) ≤ 1)
    (h_eq_hyp_8556 : w.valuation L T.matrixDef_726 ≤ 1) : ∀ t ∈ T.forms, w.valuation L t ≤ 1 := by
  have h_step_hyp_10222 : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.norm_le_lem_1096 i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold AbelianHeightsNs136.norm_le_lem_1096
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (coeff_prod_le_lem_4 (w.valuation L) _ _ (fun σ' => h_step_hyp_7972 i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact h_eq_hyp_8556
  · exact coeff_prod_le_lem_4 (w.valuation L) _ _ (h_step_hyp_7972 i) k
  · exact h_step_hyp_10222 i _ (h_val_hyp_120 i) k
  · exact h_step_hyp_10222 i _ (fun σ => by simpa using hz i σ) k
  · exact coeff_prod_le_lem_4 (w.valuation L) _ _ (h_step_hyp_19990 j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (h_step_hyp_19990 j a) _)

theorem log_height_log_abs_eq_lem (z : ℤ) : Height.logHeight₁ (z : ℚ) = artinGaloisDef z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, artinGaloisDef]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := log_height_log_abs_eq_lem (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, artinGaloisDef, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem log_height_coeff_le_lem {a : ℚ[X]} {h : ℝ} (ha : AbelianHeightsNs252 a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, h_le_hyp_3986, hz⟩ := ha
  obtain ⟨z, matrix_linear_eq_lem_8390, combinatorics_graph_ne_zero_lem_98⟩ := hz k
  rw [matrix_linear_eq_lem_8390, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = artinGaloisDef z + Real.log M := by rw [Height.logHeight₁_inv, log_height_log_abs_eq_lem, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def finPlaceIdealCoprimeDef (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem padic_val_prime_ne_zero_lem {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : finPlaceIdealCoprimeDef s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem padic_val_eq_of_prime_lem_18 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (finPlaceIdealCoprimeDef s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have primeSpectrumIdealPrimeDef : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have convex_measure_prop_lem_1812 : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a convex_measure_prop_lem_1812).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from padic_val_prime_ne_zero_lem (fun q hq => (hs q (primeSpectrumIdealPrimeDef hq)).ne_zero) n),
        hz, ih primeSpectrumIdealPrimeDef]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a convex_measure_prop_lem_1812⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [finPlaceIdealCoprimeDef, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem log_height_log_abs_le_lem {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (finPlaceIdealCoprimeDef s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold finPlaceIdealCoprimeDef
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have deriv_coeff_nat_deg_le_lem_6 : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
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
          rw [deriv_coeff_nat_deg_le_lem_6]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def abelianHeightsDef_834 (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def abelianHeightsDef_690 (δ B : ℕ) : ℕ := δ * abelianHeightsDef_834 δ B + 2 * B + δ + 2

def IsAbelianHeightsLePred38 (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem abelian_heights_le_lem_844 (δ B : ℕ) : abelianHeightsDef_690 δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold abelianHeightsDef_690 abelianHeightsDef_834
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have core_arithmetic_eq_lem_23628 : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section IsPolynomialRingsEqPred890
variable [IsGalois ℚ L]

def abelianHeightsDef_474 {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (w : CoreArithmeticInjNs2 L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, ArtinGaloisNs3068 w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact val_iff_lem_158 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).mvpoly_poly_eq_lem_14⟩

def abelianHeightsDef_804 {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (w : CoreArithmeticInjNs2 L) (q : ℕ) (σ σ' : ι) : abelianHeightsDef_474 Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem card_deg_exists_lem {w : CoreArithmeticInjNs2 L} {q : ℕ} (B : ℕ) : ArtinGaloisNs3068 w q (B : ℤ) ((q : L) ^ B) := by
  rw [artin_galois_iff_lem_16, map_pow, zpow_natCast]

theorem card_deg_ne_lem (h_step_hyp_9082 : GaloisCardDegStruct) (h_step_hyp_41950 : IsPrimePrimeEqPred) {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (w : CoreArithmeticInjNs2 L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.AbelianHeightsNs314 w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, IsCoreArithmeticLePred428 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ArtinGaloisNs3068 w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ ArtinGaloisNs3068 w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, h_step_hyp_29860, h_step_hyp_47560, h_step_hyp_52052⟩ := h_step_hyp_9082 L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := val_ne_zero_lem_44 hq
  have hu1 : w.valuation L (q : L) < 1 := val_lt_of_prime_spectrum_ideal_norm_lem_2 hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → abelianHeightsDef_474 Φ w q →+ L := fun j => abelianHeightsDef_804 Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : abelianHeightsDef_474 Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have core_arithmetic_eq_zero_lem_46 : ∀ j g, ArtinGaloisNs3068 w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).core_arithmetic_prop_lem_12 (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ ArtinGaloisNs3068 w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have coeff_ne_zero_of_val_lem : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, coeff_ne_zero_of_val_lem⟩
    have zmodDef_48 : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ abelianHeightsDef_474 Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [zmodDef_48]
      have := (card_deg_exists_lem (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ ArtinGaloisNs3068 w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [zmodDef_48, zmodDef_48, ← mul_sub]
    intro IsSumExistsPred28
    rw [artin_galois_iff_lem_16, map_mul] at IsSumExistsPred28
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ coeff_ne_zero_of_val_lem
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := abelian_heights_lt_lem_48 hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (IsSumExistsPred28.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := h_step_hyp_41950 L (abelianHeightsDef_474 Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, h_step_hyp_29860, h_step_hyp_47560⟩ (C + 1)
    hq core_arithmetic_eq_zero_lem_46 hfC
  let x : abelianHeightsDef_474 Φ w q := ⟨a₀, h_step_hyp_29860, h_step_hyp_47560⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij IsSumExistsPred28 => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine IsSumExistsPred28.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := h_step_hyp_52052 i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have h_step_hyp_47216 : ArtinGaloisNs3068 w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (card_deg_exists_lem (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).core_arithmetic_prop_lem_12 (g.2.2 _))
    rw [heq, val_eq_lem_30 hq (M := (C : ℤ)) (by push_cast; omega) _ h_step_hyp_47216]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem card_deg_lt_lem (h_step_hyp_51614 : GaloisCardDegStruct2) {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (w : CoreArithmeticInjNs2 L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ArtinGaloisNs3068 w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.MatrixLinearExpansionNs w i → ArtinGaloisNs3068 w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.MatrixLinearExpansionNs w i → ArtinGaloisNs3068 w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, IsPolyCoeffNatDegLePred6, ha₀⟩ := h_step_hyp_51614 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have zmodDef_48 : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have polynomial_rings_eq_lem_774 : ArtinGaloisNs3068 w q 1 ((q : L) ^ (B + 1)) := (card_deg_exists_lem (B + 1)).mono hq (by omega)
  have polynomial_rings_eq_lem_1442 : ArtinGaloisNs3068 w q 0 ((q : L) ^ (B + 1)) := (card_deg_exists_lem (B + 1)).mono hq (by omega)
  have matrix_linear_le_lem_796 : ArtinGaloisNs3068 w q 0 (1 : L) := artin_galois_iff_lem_30.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt IsPolyCoeffNatDegLePred6 (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [zmodDef_48]
    by_cases hi : Φ.MatrixLinearExpansionNs w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add matrix_linear_le_lem_796).add polynomial_rings_eq_lem_1442
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add polynomial_rings_eq_lem_1442
  · rw [zmodDef_48, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add polynomial_rings_eq_lem_774
  · rw [zmodDef_48, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end IsPolynomialRingsEqPred890

section Approx
variable [IsGalois ℚ L]

theorem card_deg_sum_lt_lem (h_step_hyp_9082 : GaloisCardDegStruct) (h_step_hyp_41950 : IsPrimePrimeEqPred) (h_step_hyp_40702 : LogCardDegStruct) {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι)
    (Ps : Finset ℕ) (w : ℕ → CoreArithmeticInjNs2 L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.AbelianHeightsNs314 (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, IsCoreArithmeticLePred428 (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      AbelianHeightsNs252 b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, ArtinGaloisNs3068 (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ ArtinGaloisNs3068 (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    card_deg_ne_lem h_step_hyp_9082 h_step_hyp_41950 Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, IsPolyCoeffNatDegLePred6, h_eq_hyp_7448, happ, coeff_ne_zero_of_val_lem, hinj⟩ := h_step_hyp_40702 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, IsPolyCoeffNatDegLePred6, h_eq_hyp_7448, coeff_ne_zero_of_val_lem, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have h_abs_hyp_114 : ∀ i, ArtinGaloisNs3068 (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, h_step_hyp_18170, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij IsSumExistsPred28 => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((h_abs_hyp_114 i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, artin_galois_iff_lem_16] at IsSumExistsPred28
    exact CombinatoricsGraphDenseNs.core_arithmetic_le_lem_3860 _ (artin_galois_iff_lem_16.1 ((h_abs_hyp_114 i).core_arithmetic_prop_lem_12 (h_abs_hyp_114 j)))
      (fun h' => h_step_hyp_18170 i j hij (artin_galois_iff_lem_16.2 h')) IsSumExistsPred28
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, val_eq_lem_30 hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((h_abs_hyp_114 Φ.i₀).core_arithmetic_prop_lem_12 (h_abs_hyp_114 i))]
    exact hbase i hi

theorem log_card_deg_ne_zero_lem (h_step_hyp_51614 : GaloisCardDegStruct2) (h_step_hyp_40702 : LogCardDegStruct) {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι)
    (Ps : Finset ℕ) (w : ℕ → CoreArithmeticInjNs2 L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.AbelianHeightsNs314 (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      AbelianHeightsNs252 b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.MatrixLinearExpansionNs (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.MatrixLinearExpansionNs (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => card_deg_lt_lem h_step_hyp_51614 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, IsPolyCoeffNatDegLePred6, h_eq_hyp_7448, happ, coeff_ne_zero_of_val_lem, -⟩ := h_step_hyp_40702 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, IsPolyCoeffNatDegLePred6, h_eq_hyp_7448, coeff_ne_zero_of_val_lem, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have h_abs_hyp_114 : ArtinGaloisNs3068 (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, h_step_hyp_47996, h_norm_le_hyp_172⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, val_eq_lem_30 hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((h_step_hyp_47996 i hi).add (h_abs_hyp_114.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, val_eq_lem_30 hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((h_norm_le_hyp_172 i hi).add h_abs_hyp_114), map_pow]

theorem log_card_deg_lt_lem (h_step_hyp_51614 : GaloisCardDegStruct2) (h_step_hyp_40702 : LogCardDegStruct) {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι)
    (Ps : Finset ℕ) (w : ℕ → CoreArithmeticInjNs2 L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.AbelianHeightsNs314 (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      AbelianHeightsNs252 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, ArtinGaloisNs3068 (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.MatrixLinearExpansionNs (w q) i → ArtinGaloisNs3068 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.MatrixLinearExpansionNs (w q) i → ArtinGaloisNs3068 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => h_step_hyp_51614 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have matrix_linear_le_lem_796 : ∀ q, ArtinGaloisNs3068 (w q) q 0 (1 : L) := fun q => artin_galois_iff_lem_30.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, ArtinGaloisNs3068 (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.MatrixLinearExpansionNs (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (matrix_linear_le_lem_796 q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, IsPolyCoeffNatDegLePred6, h_eq_hyp_7448, happ, -, -⟩ := h_step_hyp_40702 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, IsPolyCoeffNatDegLePred6, h_eq_hyp_7448, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have h_abs_hyp_114 : ArtinGaloisNs3068 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (h_abs_hyp_114.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact h_abs_hyp_114.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact h_abs_hyp_114.add (((ha q hq).2 i).2 hi)
end Approx

end Arithmetic2.WittSubspaceWeightNs10.Loc
