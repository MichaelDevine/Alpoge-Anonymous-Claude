module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 Real

private theorem abelian_heights_eq_lem_2794 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem polynomial_rings_eq_zero_lem_318 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem polynomial_rings_ne_zero_lem_100 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

private theorem abelian_heights_eq_lem_468 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := artin_galois_mem_lem_24 z ha hi
  rw [mul_inv_cancel₀ h0, polynomial_rings_ne_zero_lem_100] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem polynomial_rings_eq_lem_4792 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem polynomial_rings_le_lem_954 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial_2 a) ≤ w.bound (factorial_2 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_2 c = factorial_2 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial_2 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial_2 a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem mvpoly_poly_prop_lem_302 {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : Bounded2 g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem poly_mem_lem_28 {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem val_le_lem_236 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem val_eq_lem_416 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using val_le_lem_236 O hi (inv_ne_zero h0)

private theorem val_exists_lem_80 {P : Pair} {m k : ℕ} {f : P.K} (hf : IsValExistsPred36 P m k f) (core_arithmetic_eq_zero_lem_46 : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : IsDivisorial ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.matrixDetDef_90 u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.matrixDetDef_90 u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, matrix_eq_zero_lem_168, hc, hu⟩ := hf O b hO ht
  refine ⟨u, matrix_eq_zero_lem_168, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.matrixDetDef_90 u ^ m) ≠ 0 :=
    div_ne_zero core_arithmetic_eq_zero_lem_46 (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ matrix_eq_zero_lem_168))
  have he : P.x b ^ k / f * P.matrixDetDef_90 u ^ m = (f / (P.x b ^ k * P.matrixDetDef_90 u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact val_le_lem_236 O hc hc0

private theorem polynomial_rings_le_lem_768 (hPL : WittSubspaceNs188) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : Place F) (h : ¬ ∃ v, w = .inr v ∧ ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y v) :
    IsAbelianHeightsExistsPred190 w c ≤ IsWittSubspaceExistsPred294 P y w := by
  have hn : 0 ≤ w.logNorm := ((hPL F).2.1 w 1 1).2.2.1
  have hc : IsAbelianHeightsExistsPred190 w c ≤ w.logNorm := by
    unfold IsAbelianHeightsExistsPred190; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : IsWittSubspaceExistsPred294 P y (.inl v) ≥ 0 := by
      unfold IsWittSubspaceExistsPred294; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show Place.logNorm (Sum.inl v : Place F) = 0 from rfl).le.trans h0)
  · have hm : WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold IsWittSubspaceExistsPred294
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem polynomial_rings_eq_lem_1684 : PolynomialRingsNs422 := by
  intro hPL G G' h_step_hyp_58680 hS h_step_hyp_36616 h_step_hyp_16184 h_step_hyp_4060 g P T m k N f h_step_hyp_48964 hT hDiv core_arithmetic_eq_zero_lem_46 F _ _ z w hz
  have hG := h_step_hyp_58680.1
  have h_le_hyp_15198 := h_step_hyp_48964.1
  have h_eq_hyp_7442 := h_step_hyp_48964.2.1
  have matrix_eq_lem_1888 := (h_step_hyp_36616 g P T m k N f h_step_hyp_48964 hT).1
  let E : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, h_le_hyp_15198.2.1⟩
  have h_mem_hyp_2498 := hS.1
  have h_step_hyp_56674 := hS.2.1
  have h_le_hyp_2986 : g + 2 ≤ G g := witt_subspace_le_lem_236 hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans h_le_hyp_2986
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have matrix_linear_eq_lem_12938 : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (combinatorics_graph_le_lem_1586 hG (show 4 ≤ 99 by norm_num) g).trans (h_step_hyp_58680.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → AlgOfSize s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (artin_galois_prop_lem_3028 (hs.trans hfin) hx)
  have hgen : IsWittSubspaceMemPred14 (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (artin_galois_prop_lem_3028 hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := witt_subspace_le_lem_236 hG g
    have := h_le_hyp_15198.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := h_eq_hyp_7442; omega
  have hxs : ∀ b, AlgOfSize g (P.x ∘ T) (P.x b) := h_le_hyp_15198.2.2.1
  have h_step_hyp_54252 : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (h_mem_hyp_2498 E g _ _ (hxs b) (hxs b)).2.2.2.1
  have primeSpectrumIdealPrimeDef : ∀ b j, AlgOfSize (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (h_mem_hyp_2498 E (G g) _ _ (artin_galois_prop_lem_3028 c0 (hxs j)) (h_step_hyp_54252 b)).2.1
  have h_step_hyp_31584 : ∀ i, AlgOfSize (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (h_mem_hyp_2498 E (G g) _ _ (matrix_eq_lem_1888 i) (matrix_eq_lem_1888 i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → AlgOfSize (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (h_step_hyp_56674 E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact matrix_eq_lem_1888 i
      | some c => exact artin_galois_prop_lem_3028 c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, mvpoly_poly_prop_lem_302 _ (by omega), mvpoly_poly_prop_lem_302 _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have h_mem_hyp_786 : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (h_step_hyp_54252 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (matrix_eq_lem_1888 i)
  have h_mem_hyp_3448 : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (h_step_hyp_31584 i)
  have hl := (hPL F).1 w
  have supp_coeff_le_of_mvpoly_poly_lem_80 := (hPL F).2.1 w
  have h_step_hyp_32686 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have h_step_hyp_61268 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h_step_hyp_32686 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x matrix_linear_eq_lem_4104)) := fun b => by
    rw [polynomial_rings_eq_lem_496]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x matrix_linear_eq_lem_4104)) := by
    have := hle 0
    rwa [P.x_zero, polynomial_rings_ne_zero_lem_100, ← pow_zero (1 : F), polynomial_rings_eq_lem_4792 hPL, pow_zero] at this
  have h_lt_hyp_1150 : 0 < w.norm (z.val (P.x matrix_linear_eq_lem_4104)) := zero_lt_one.trans_le hb01
  obtain ⟨core_arithmetic_le_lem_4728, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact core_arithmetic_eq_zero_lem_46 (funext h)
  haveI : Nonempty (Fin N) := ⟨core_arithmetic_le_lem_4728⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have h_val_hyp_300 : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [matrix_linear_eq_zero_lem_1390]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have h_step_hyp_23614 : z.val (f core_arithmetic_le_lem_4728) ≠ 0 := by
    have h := artin_galois_mem_lem_24 z (hfA core_arithmetic_le_lem_4728) (h_mem_hyp_3448 core_arithmetic_le_lem_4728)
    rw [mul_inv_cancel₀ hi1, polynomial_rings_ne_zero_lem_100] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have h_lt_hyp_534 : 0 < w.norm (z.val (f i0)) := (h_step_hyp_61268 _ h_step_hyp_23614).trans_le (h_val_hyp_300 core_arithmetic_le_lem_4728)
  have h_step_hyp_25750 : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at h_lt_hyp_534; exact lt_irrefl _ h_lt_hyp_534
  have h_ne_zero_hyp : f i0 ≠ 0 := fun h => h_step_hyp_25750 (by rw [h, polynomial_rings_eq_zero_lem_318])
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_ne_zero_hyp_1932⟩ : ∃ matrix_det_ne_zero_of_lin_indep_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4 = P.x matrix_linear_eq_lem_4104 ^ k / f i0 := ⟨_, rfl⟩
  have h_ne_zero_hyp_2068 : matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0 := by rw [h_ne_zero_hyp_1932]; exact div_ne_zero (pow_ne_zero _ (P.x_ne matrix_linear_eq_lem_4104)) h_ne_zero_hyp
  have h_step_hyp_48870 : AlgOfSize (G (G g)) (P.x ∘ T) matrix_det_ne_zero_of_lin_indep_lem_4 := h_ne_zero_hyp_1932 ▸ hbs matrix_linear_eq_lem_4104 i0 h_ne_zero_hyp
  have h_step_hyp_15590 : z.val matrix_det_ne_zero_of_lin_indep_lem_4 = z.val (P.x matrix_linear_eq_lem_4104) ^ k * (z.val (f i0))⁻¹ := by
    rw [h_ne_zero_hyp_1932, div_eq_mul_inv, artin_galois_mem_lem_24 z (z.A.pow_mem (hxA matrix_linear_eq_lem_4104) k) (h_mem_hyp_3448 i0), abelian_heights_eq_lem_2794 z (hxA matrix_linear_eq_lem_4104),
      abelian_heights_eq_lem_468 z (hfA i0) (h_mem_hyp_3448 i0) h_ne_zero_hyp]
  have h_step_hyp_52364 : w.norm (z.val matrix_det_ne_zero_of_lin_indep_lem_4) = w.norm (z.val (P.x matrix_linear_eq_lem_4104)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [h_step_hyp_15590, (hl _ _).1, polynomial_rings_eq_lem_4792 hPL, (hl _ 1).2.1]
  have h_lt_hyp_2052 : 0 < w.norm (z.val matrix_det_ne_zero_of_lin_indep_lem_4) := by rw [h_step_hyp_52364]; positivity
  have h_eq_hyp_322 : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val matrix_det_ne_zero_of_lin_indep_lem_4)) := by
    rw [← polynomial_rings_eq_lem_496, ← matrix_linear_eq_zero_lem_1390, h_step_hyp_52364, log_mul (pow_ne_zero _ h_lt_hyp_1150.ne') (inv_ne_zero h_lt_hyp_534.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x matrix_linear_eq_lem_4104 := ⟨_, rfl⟩
  have matrix_linear_eq_lem_4026 : ∀ j, t j = P.x j / P.x matrix_linear_eq_lem_4104 := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => matrix_linear_eq_lem_4026 j ▸ hA (by omega) (primeSpectrumIdealPrimeDef matrix_linear_eq_lem_4104 j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x matrix_linear_eq_lem_4104))⁻¹ := fun j => by
    rw [matrix_linear_eq_lem_4026, div_eq_mul_inv, artin_galois_mem_lem_24 z (hxA j) (h_mem_hyp_786 matrix_linear_eq_lem_4104), abelian_heights_eq_lem_468 z (hxA matrix_linear_eq_lem_4104) (h_mem_hyp_786 matrix_linear_eq_lem_4104) (P.x_ne matrix_linear_eq_lem_4104)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one h_lt_hyp_1150]
    exact hle j
  have log_height_le_lem_26 := fun O hO (h_eq_hyp_4800 : ∀ j, t j ∈ O) =>
    val_exists_lem_80 (hDiv i0) h_ne_zero_hyp matrix_linear_eq_lem_4104 O hO (fun j => matrix_linear_eq_lem_4026 j ▸ h_eq_hyp_4800 j)
  have hB : log (w.bound (factorial_2 (G (G (G (G g)))))) ≤ log (w.bound (factorial_2 (G' g))) :=
    log_le_log (zero_lt_one.trans_le (supp_coeff_le_of_mvpoly_poly_lem_80 _ 1).1) (polynomial_rings_le_lem_954 hPL w hfin)
  have h_le_hyp_7124 : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have h_le_hyp_4022 : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg h_le_hyp_7124 (by positivity)
  by_cases h_mem_hyp_3830 : ∃ v, w = .inr v ∧ ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := h_mem_hyp_3830
    have h_step_hyp_35970 : IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w = 0 := by
      unfold IsWittSubspaceExistsPred294
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, h_nat_deg_le_hyp_12⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have abelianHeightsDef_168 := polynomial_rings_mem_of_mvpoly_poly_lem_264 z t htA (P.g j)
    rw [← h_nat_deg_le_hyp_12] at abelianHeightsDef_168
    have h_step_hyp_46954 : z.val h = (z.val (P.x matrix_linear_eq_lem_4104))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [abelianHeightsDef_168.2, ← matrix_linear_eq_of_mvpoly_poly_lem_186 (P.homogeneous j)]
      have h_eq_hyp_9734 : (fun l => z.val (t l)) = fun i => (z.val (P.x matrix_linear_eq_lem_4104))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [h_eq_hyp_9734]
    have h_eq_hyp_2362 : 1 ≤ w.norm (z.val h) := by
      rw [h_step_hyp_46954, (hl _ _).1, polynomial_rings_eq_lem_4792 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos h_lt_hyp_1150 _), hwv]
      simp only [Place.norm]
      exact hj matrix_linear_eq_lem_4104
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := fun h0 => by
      rw [h0, polynomial_rings_eq_zero_lem_318, (hl 0 0).2.2.2.1.2 rfl] at h_eq_hyp_2362; exact absurd h_eq_hyp_2362 (by norm_num)
    have h_step_hyp_46166 : AlgOfSize (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (h_step_hyp_56674 E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => matrix_linear_eq_lem_4026 l ▸ primeSpectrumIdealPrimeDef matrix_linear_eq_lem_4104 l) ⟨X 0 ^ 0, P.g j,
        mvpoly_poly_prop_lem_302 _ (Nat.zero_le _), witt_subspace_prop_of_mvpoly_poly_lem_190 (c0.trans c1) (h_le_hyp_15198.2.2.2 j), h_nat_deg_le_hyp_12 ▸ infPlaceFinPlaceDiscrDef, ?_⟩
      rw [← h_nat_deg_le_hyp_12, mul_inv_cancel₀ infPlaceFinPlaceDiscrDef]; simp
    have h_mem_hyp_1776 : h⁻¹ ∈ z.A := hA (by omega) h_step_hyp_46166
    have h_step_hyp_29322 : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [abelian_heights_eq_lem_468 z abelianHeightsDef_168.1 h_mem_hyp_1776 infPlaceFinPlaceDiscrDef, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ h_eq_hyp_2362
    obtain ⟨t', h_ne_zero_hyp_1562, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have h_step_hyp_18912 : IsValExistsPred56 (G (G (G g))) P T m t' matrix_det_ne_zero_of_lin_indep_lem_4 := by
      refine ⟨abelian_heights_prop_lem_648 (c0.trans (c1.trans c2)) h_le_hyp_15198, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        artin_galois_prop_lem_3028 c2 h_step_hyp_48870, h_ne_zero_hyp_2068, ?_⟩
      · rw [h_ne_zero_hyp_1562]; exact h_step_hyp_46166
      · rw [ht's, matrix_linear_eq_lem_4026]; exact artin_galois_prop_lem_3028 c2 (primeSpectrumIdealPrimeDef matrix_linear_eq_lem_4104 l)
      · intro O hO hC
        have h_step_hyp_50426 : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := log_height_le_lem_26 O hO h_step_hyp_50426
        refine ⟨u, hu ⟨j, ?_⟩, h_ne_zero_hyp_1932 ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x matrix_linear_eq_lem_4104) (P.g j) = h := by rw [h_nat_deg_le_hyp_12, htd]
        rw [hm]
        exact val_eq_lem_416 O (h_nat_deg_le_hyp_12 ▸ poly_mem_lem_28 O t h_step_hyp_50426 (P.g j)) (h_ne_zero_hyp_1562 ▸ hC.2 0) infPlaceFinPlaceDiscrDef
    obtain ⟨u, hu, hineq⟩ := h_step_hyp_4060 (G (G (G g))) P T m (P.M + 1 + 1) t' matrix_det_ne_zero_of_lin_indep_lem_4 h_step_hyp_18912 F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [h_ne_zero_hyp_1562]; exact h_step_hyp_29322, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => artin_galois_prop_lem_3028 hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [h_eq_hyp_322, h_step_hyp_35970, add_zero]
    have hinv : log⁺ (w.norm (z.val matrix_det_ne_zero_of_lin_indep_lem_4))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (h_step_hyp_32686 (z.val matrix_det_ne_zero_of_lin_indep_lem_4))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [h_step_hyp_52364, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (h_step_hyp_32686 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val matrix_det_ne_zero_of_lin_indep_lem_4))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left h_le_hyp_7124 (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, matrix_eq_zero_lem_168, hineq⟩ := h_step_hyp_16184 (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => matrix_det_ne_zero_of_lin_indep_lem_4)
      (abelian_heights_prop_lem_648 (c0.trans (c1.trans c2)) h_le_hyp_15198) hT (by omega) (by omega) hm1
      (fun l => by rw [matrix_linear_eq_lem_4026]; exact artin_galois_prop_lem_3028 c2 (primeSpectrumIdealPrimeDef matrix_linear_eq_lem_4104 l)) (fun _ => artin_galois_prop_lem_3028 c2 h_step_hyp_48870) ⟨0, h_ne_zero_hyp_2068⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := log_height_le_lem_26 O hO hC.2; exact ⟨u, 0, h_ne_zero_hyp_1932 ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (supp_coeff_le_of_mvpoly_poly_lem_80 _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => artin_galois_prop_lem_3028 hfin (hu l), matrix_eq_zero_lem_168⟩, ?_⟩
    rw [h_eq_hyp_322]
    have abs_eq_lem_1044 := polynomial_rings_le_lem_768 hPL P (z.val ∘ P.x) (z.val ∘ u) w h_mem_hyp_3830
    have hB1 : 0 < w.bound (factorial_2 (G (G (G (G g))))) := zero_lt_one.trans_le (supp_coeff_le_of_mvpoly_poly_lem_80 _ 1).1
    have h_step_hyp_51740 : 0 < w.norm (z.val (P.matrixDetDef_90 u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (h_step_hyp_32686 _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have diff_on_diff_exists_lem_8 := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos h_lt_hyp_2052 h_step_hyp_51740).ne', log_mul h_lt_hyp_2052.ne' h_step_hyp_51740.ne', log_pow] at diff_on_diff_exists_lem_8
    have matrix_eq_lem_588 : 0 ≤ (m : ℝ) * (IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w - IsAbelianHeightsExistsPred190 w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 abs_eq_lem_1044)
    have he : (m : ℝ) * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) +
        IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.matrixDetDef_90 u))) +
        m * (IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w - IsAbelianHeightsExistsPred190 w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end Arithmetic2.DivisorialModels
