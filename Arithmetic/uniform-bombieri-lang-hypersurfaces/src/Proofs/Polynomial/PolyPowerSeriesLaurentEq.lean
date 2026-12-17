module
public import Proofs.Matrix.MatrixZmodPrimeEq8
public import Proofs.Polynomial.PolyLaurentMatrix5
public import Proofs.Matrix.MatrixSubmoduleZmodEqZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma finset_sum_eq_lem_22 {M : Type*} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ}
    (h : ∀ i, min a b ≤ i → f i = 0) :
    ∑ i ∈ Finset.range a, f i = ∑ i ∈ Finset.range b, f i := by
  rcases le_total a b with hab | hab
  · exact Finset.sum_subset (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
      (fun i _ hi => h i (by simp only [Finset.mem_range] at hi; omega))
  · exact (Finset.sum_subset (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
      (fun i _ hi => h i (by simp only [Finset.mem_range] at hi; omega))).symm

private lemma power_series_laurent_le_lem_3 (e : ℕ) (S : PowerSeries ℂ) (n : ℤ) :
    ((HahnSeries.single (-1 : ℤ) (1 : ℂ) : LaurentSeries ℂ) ^ e *
        HahnSeries.ofPowerSeries ℤ ℂ S).coeff n =
      if 0 ≤ n + e then PowerSeries.coeff (n + e).toNat S else 0 := by
  rw [HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  have h1 : n - e • (-1 : ℤ) = n + e := by simp
  rw [h1]
  by_cases hn : 0 ≤ n + e
  · have h2 : ¬ (n + e < 0) := by omega
    simp only [h2, hn, ↓reduceIte]
    rw [show (n + e).natAbs = (n + e).toNat by omega]
  · have h2 : n + e < 0 := by omega
    simp only [h2, hn, ↓reduceIte]

private def AuxNs902 (x : ℂ) (S : PowerSeries ℂ) (v : ℂ) : Prop :=
  (Summable fun n => ‖PowerSeries.coeff n S * x ^ n‖) ∧
    HasSum (fun n => PowerSeries.coeff n S * x ^ n) v

private lemma power_series_coeff_of_complex_lem (x : ℂ) {S : PowerSeries ℂ} (e : ℕ)
    (h : ∀ n, n ≠ e → PowerSeries.coeff n S = 0) :
    AuxNs902 x S (PowerSeries.coeff e S * x ^ e) :=
  ⟨(hasSum_single e fun n hn => by simp [h n hn]).summable,
    hasSum_single e fun n hn => by simp [h n hn]⟩

private lemma power_series_of_complex_lem_5 (x r : ℂ) : AuxNs902 x (PowerSeries.C r) r := by
  simpa using power_series_coeff_of_complex_lem x (S := PowerSeries.C r) 0
    (fun n hn => by simp [PowerSeries.coeff_C, hn])

private lemma power_series_of_complex_lem (x : ℂ) : AuxNs902 x PowerSeries.X x := by
  simpa using power_series_coeff_of_complex_lem x (S := PowerSeries.X) 1
    (fun n hn => by simp [PowerSeries.coeff_X, hn])

private lemma AuxNs902.mul {x u v : ℂ} {S T : PowerSeries ℂ} (hS : AuxNs902 x S u)
    (hT : AuxNs902 x T v) : AuxNs902 x (S * T) (u * v) := by
  have key : ∀ n, PowerSeries.coeff n (S * T) * x ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.coeff kl.1 S * x ^ kl.1) * (PowerSeries.coeff kl.2 T * x ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl aux_sym_8910 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at aux_sym_8910
    rw [← aux_sym_8910, pow_add]
    ring
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hS.1 hT.1
  refine ⟨by simpa only [key] using hsum, ?_⟩
  simp only [key]
  convert hsum.of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hS.1 hT.1, hS.2.tsum_eq,
    hT.2.tsum_eq]

private lemma AuxNs902.pow {x v : ℂ} {S : PowerSeries ℂ} (hS : AuxNs902 x S v) (k : ℕ) :
    AuxNs902 x (S ^ k) (v ^ k) := by
  induction k with
  | zero => simpa using power_series_of_complex_lem_5 x 1
  | succ k ih => simpa only [pow_succ] using ih.mul hS

private lemma AuxNs902.aux_sym_39 {ι : Type*} (s : Finset ι) {x : ℂ} {S : ι → PowerSeries ℂ} {v : ι → ℂ}
    (h : ∀ i ∈ s, AuxNs902 x (S i) (v i)) : AuxNs902 x (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  refine ⟨?_, ?_⟩
  · simp only [map_sum, Finset.sum_mul]
    exact (summable_sum fun i hi => (h i hi).1).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => norm_sum_le _ _
  · simp only [map_sum, Finset.sum_mul]
    exact hasSum_sum fun i hi => (h i hi).2

private lemma norm_of_complex_lem_12 {A : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : AuxNs6266 1 A f β) (τ : ℍ) :
    Summable fun n => ‖β n * Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ n‖ := by
  let τ' : ℍ := UpperHalfPlane.mk ((τ : ℂ) / 2) (by
    have := τ.im_pos
    simp only [Complex.div_ofNat_im, UpperHalfPlane.coe_im]
    linarith)
  set q' := Function.Periodic.qParam ((1 : ℕ) : ℝ) τ'
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) τ = q' ^ 2 := by
    simp only [q', Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    simp only [τ']
    push_cast
    ring
  have hq' : ‖q'‖ < 1 := Function.Periodic.norm_qParam_lt_one (by norm_num) τ'.im_pos
  have hlim : Filter.Tendsto (fun n => ‖β n * q' ^ n‖) Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using ((h.2 τ').summable.tendsto_atTop_zero).norm
  have aux_sym_398 := hlim.eventually (Iio_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => ‖q'‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hq') ?_
  filter_upwards [aux_sym_398] with n hn
  have e1 : β n * (q' ^ 2) ^ n = (β n * q' ^ n) * q' ^ n := by ring
  rw [norm_norm, hq, e1, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (le_of_lt hn)

private lemma finset_sum_eq_of_matrix_lem_6 {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hc : ∀ s X, s < -(A : ℤ) → c s X = 0) (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (n : ℤ) {N : ℕ} (hN : n * p + A < N) :
    matrixZmodComplexDef A c g n = ∑ X, ∑ m ∈ Finset.range N, c (n * p - m) X * g m X := by
  unfold matrixZmodComplexDef
  refine Finset.sum_congr rfl fun X _ => finset_sum_eq_lem_22 fun m hm => ?_
  rw [hc _ _ (by omega), zero_mul]

private lemma eq_zero_of_matrix_zmod_lem_3 {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hc : ∀ s X, s < -(A : ℤ) → c s X = 0) (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    {n : ℤ} (hn : n * p + A < 0) : matrixZmodComplexDef A c g n = 0 := by
  rw [finset_sum_eq_of_matrix_lem_6 hc g n (N := 0) (by omega)]
  simp

private lemma power_series_complex_mem_of_matrix_lem {a : ℕ → ℤ} {A E : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : ∀ s X, s < -(A : ℤ) → c s X = 0)
    (hc' : ∀ s X, s < -((A + p : ℕ) : ℤ) → (∑ k ∈ Finset.range ((s + A + p).toNat + 1),
      (a k : ℂ) * c (s + p - p * (k : ℤ)) X) = 0)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (h_step_6701 : A < (E + 1) * p) {S : PowerSeries ℂ}
    (hS : ∀ n : ℕ, PowerSeries.coeff n S = matrixZmodComplexDef A c g ((n : ℤ) - E)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun k => (a k : ℂ)) * S) =
      matrixZmodComplexDef (A + p) (fun m X => ∑ k ∈ Finset.range ((m + A + p).toNat + 1),
        (a k : ℂ) * c (m + p - p * (k : ℤ)) X) g ((n : ℤ) - (E + 1)) := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_step_13758 : (A : ℤ) < (E + 1) * p := by exact_mod_cast h_step_6701
  set N : ℕ := n * p + A + n + 1 with hN
  have hN' : (N : ℤ) = n * p + A + n + 1 := by simp [hN]
  set R : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ → ℂ :=
    fun i X m => (a i : ℂ) * (c (((n : ℤ) - i - E) * p - m) X * g m X) with h_step_42806
  have hR : ∀ i X m, n < i → R i X m = 0 := by
    intro i X m hi
    have h1 : ((n : ℤ) - i - E) * p ≤ (-(E : ℤ) - 1) * p :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    simp only [h_step_42806]
    rw [hc _ _ (by nlinarith), zero_mul, mul_zero]
  have hL : PowerSeries.coeff n (PowerSeries.mk (fun k => (a k : ℂ)) * S) =
      ∑ i ∈ Finset.range N, ∑ X, ∑ m ∈ Finset.range N, R i X m := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (finset_sum_eq_lem_22 fun i hi =>
      Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m _ => hR i X m (by omega))
    have hi' : i ≤ n := by simp only [Finset.mem_range] at hi; omega
    have e1 : (((n - i : ℕ) : ℤ) - E) = (n : ℤ) - i - E := by push_cast [Nat.cast_sub hi']; ring
    simp only [PowerSeries.coeff_mk, hS, e1]
    have h1 : ((n : ℤ) - i - E) * p ≤ n * p :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [finset_sum_eq_of_matrix_lem_6 hc g _ (N := N) (by rw [hN']; nlinarith), Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
  have h_step_17170 : matrixZmodComplexDef (A + p) (fun m X => ∑ k ∈ Finset.range ((m + A + p).toNat + 1),
        (a k : ℂ) * c (m + p - p * (k : ℤ)) X) g ((n : ℤ) - (E + 1)) =
      ∑ i ∈ Finset.range N, ∑ X, ∑ m ∈ Finset.range N, R i X m := by
    have h2 : ((n : ℤ) - (E + 1)) * p + p ≤ n * p := by nlinarith
    rw [finset_sum_eq_of_matrix_lem_6 hc' g _ (N := N) (by push_cast; rw [hN']; nlinarith)]
    calc _ = ∑ X, ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range N, R i X m := by
          refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine (Finset.sum_congr rfl fun i _ => ?_).trans (finset_sum_eq_lem_22 fun i hi => ?_)
          · simp only [h_step_42806]
            rw [mul_assoc]
            congr 3
            ring
          · simp only [h_step_42806]
            have h3 : (i : ℤ) ≤ i * p := by nlinarith
            have h4 : ((n : ℤ) - (E + 1)) * p - m + A + p < i := by omega
            rw [hc _ _ (by nlinarith), zero_mul, mul_zero]
      _ = ∑ X, ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range N, R i X m :=
          Finset.sum_congr rfl fun X _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hL, h_step_17170]

private lemma eq_zero_of_matrix_linear_map_lem_3 (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ)
    (aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0)
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hG : AuxNs6511 G) {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : AuxNs596 G A c) :
    matrixZmodComplexDef A c (matrixLinearMapZmodDef lam) 0 = 0 := by
  classical
  obtain ⟨hW, A', d, c'', hd, aux_sym_1661, hz⟩ := hG
  have hcc := hc.aux_sym_213 aux_sym_1661
  choose z hz using hz
  set r : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℚ := fun s X => (z s X : ℚ) / d with h_step_7004
  have hr : ∀ s X, c s X = (r s X : ℂ) := by
    intro s X
    rw [hcc, hz, h_step_7004]
    push_cast
    rfl
  set P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
    ∑ X, ∑ m ∈ Finset.range (A + 1), Finsupp.single (m, X) (r (-(m : ℤ)) X) with h_step_27095
  have hP : AuxNs2393 G P := by
    refine ⟨A, c, hc, fun m X => ?_⟩
    simp only [h_step_27095, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single_of_mem X (Finset.mem_univ _)
      (fun Y _ hY => Finset.sum_eq_zero fun k _ => by simp [hY])]
    simp only [and_true, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hm
    · exact hr _ _
    · rw [Rat.cast_zero]
      exact (hc X).2.1 _ (by omega)
  have hmem : P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨G, ⟨hW, A', d, c'', hd, aux_sym_1661, fun s X => ⟨z s X, hz s X⟩⟩, hP⟩)
  have hs : ∀ x (q : ℚ), lam (Finsupp.single x q) = q * lam (Finsupp.single x 1) := fun x q => by
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
  have hl : ((lam P : ℚ) : ℂ) = matrixZmodComplexDef A c (matrixLinearMapZmodDef lam) 0 := by
    rw [h_step_27095, map_sum, Rat.cast_sum]
    unfold matrixZmodComplexDef
    simp only [zero_mul, zero_add, Int.toNat_natCast, zero_sub]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hs, Rat.cast_mul, ← hr, matrixLinearMapZmodDef]
  rw [← hl, aux_sym_6910 P hmem, Rat.cast_zero]

theorem poly_complex_le_of_matrix_lem (h_step_40867 : complexDef_569) {a : ℕ → ℤ} (ha : AuxNs6266 1 1 aux_sym_10519 (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : AuxNs6511 F)
    (hc : AuxNs596 F A c) :
    ∃ (P : Polynomial ℂ) (b : ℕ → ℂ), AuxNs6266 1 P.natDegree (fun τ => P.eval (aux_sym_10519 τ)) b ∧
      ∀ n : ℤ, matrixZmodComplexDef A c (matrixLinearMapZmodDef lam) n =
        if 0 ≤ n + P.natDegree then n * b (n + P.natDegree).toNat else 0 := by
  classical
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_step_8070 : ∀ s X, s < -(A : ℤ) → c s X = 0 := fun s X hs => (hc X).2.1 s hs
  set h_step_9939 : PowerSeries ℂ := PowerSeries.mk fun k => (a k : ℂ) with h_step_17043
  set H : PowerSeries ℂ := PowerSeries.mk fun i => matrixZmodComplexDef A c (matrixLinearMapZmodDef lam) ((i : ℤ) - A)
    with hH
  have hind : ∀ k : ℕ, ∃ (A' : ℕ) (c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ),
      AuxNs6511 (fun X τ => aux_sym_10519 τ ^ k * F X τ) ∧
      AuxNs596 (fun X τ => aux_sym_10519 τ ^ k * F X τ) A' c' ∧ A' < (k + A + 1) * p ∧
      ∀ n : ℕ, PowerSeries.coeff n (h_step_9939 ^ k * H) =
        matrixZmodComplexDef A' c' (matrixLinearMapZmodDef lam) ((n : ℤ) - ((k + A : ℕ) : ℤ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨A, c, by simpa using hF, by simpa using hc, ?_, fun n => by simp [hH]⟩
      have h1 : A < (A + 1) * p := by nlinarith [(Fact.out : p.Prime).one_lt]
      simpa using h1
    | succ k ih =>
      obtain ⟨A', c', hr, he, hlt, aux_sym_8282⟩ := ih
      have hmul : (fun X τ => aux_sym_10519 τ ^ (k + 1) * F X τ) =
          fun X τ => aux_sym_10519 τ * (aux_sym_10519 τ ^ k * F X τ) := by
        funext X τ
        ring
      have aux_sym_7719 := he.of_matrix_zmod_lem_14 ha
      rw [← hmul] at aux_sym_7719
      have hr' := hr.of_matrix_zmod_lem_14 h_step_40867 ha
      rw [← hmul] at hr'
      refine ⟨A' + p, _, hr', aux_sym_7719, by nlinarith, fun n => ?_⟩
      rw [pow_succ', mul_assoc]
      refine (power_series_complex_mem_of_matrix_lem (fun s X hs => (he X).2.1 s hs)
        (fun s X hs => (aux_sym_7719 X).2.1 s hs) _ (E := k + A) hlt aux_sym_8282 n).trans ?_
      congr 1
      push_cast
      ring
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : LaurentSeries ℂ,
      J = HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ 1 * HahnSeries.ofPowerSeries ℤ ℂ h_step_9939 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : LaurentSeries ℂ,
      h = HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ A * HahnSeries.ofPowerSeries ℤ ℂ H := ⟨_, rfl⟩
  have hJ1 : J.coeff (-1) = 1 := by
    rw [aux_sym_5952, power_series_laurent_le_lem_3]
    simp [h_step_17043, ha0]
  have hJ2 : ∀ n < -1, J.coeff n = 0 := by
    intro n hn
    rw [aux_sym_5952, power_series_laurent_le_lem_3]
    simp only [show ¬ (0 ≤ n + ((1 : ℕ) : ℤ)) by omega, ↓reduceIte]
  have h_step_15177 : ∀ n : ℤ, h.coeff n = matrixZmodComplexDef A c (matrixLinearMapZmodDef lam) n := by
    intro n
    rw [hh, power_series_laurent_le_lem_3]
    by_cases hn : 0 ≤ n + A
    · simp only [hn, ↓reduceIte, hH, PowerSeries.coeff_mk]
      congr 1
      omega
    · simp only [hn, ↓reduceIte]
      have h1 : n * p ≤ n * 1 := mul_le_mul_of_nonpos_left hp (by omega)
      exact (eq_zero_of_matrix_zmod_lem_3 h_step_8070 _ (by omega)).symm
  have hk : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0 := by
    intro k
    have e : J ^ k * h = HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ (k + A) *
        HahnSeries.ofPowerSeries ℤ ℂ (h_step_9939 ^ k * H) := by
      rw [aux_sym_5952, hh, map_mul, map_pow, pow_one, pow_add]
      ring
    obtain ⟨A', c', hr, he, -, aux_sym_8282⟩ := hind k
    rw [e, power_series_laurent_le_lem_3, zero_add, Int.toNat_natCast]
    simp only [Nat.cast_nonneg, ↓reduceIte]
    rw [aux_sym_8282, sub_self]
    exact eq_zero_of_matrix_linear_map_lem_3 lam aux_sym_6910 hr he
  obtain ⟨P, hP⟩ := poly_complex_eq_of_laurent_lem_2 hJ1 hJ2 hk
  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℂ, B = ∑ i ∈ Finset.range (P.natDegree + 1),
      PowerSeries.C (P.coeff i) * PowerSeries.X ^ (P.natDegree - i) * h_step_9939 ^ i := ⟨_, rfl⟩
  have hPJ : Polynomial.aeval J P =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ P.natDegree * HahnSeries.ofPowerSeries ℤ ℂ B := by
    rw [Polynomial.aeval_eq_sum_range, hB, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have aux_sym_8526 : i ≤ P.natDegree := by simp only [Finset.mem_range] at hi; omega
    have huw : HahnSeries.single (-1 : ℤ) (1 : ℂ) *
        HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X = 1 := by
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
      simp
    have key : HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ (P.natDegree - i) *
        HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X ^ (P.natDegree - i) = 1 := by
      rw [← mul_pow, huw, one_pow]
    have hC : algebraMap ℂ (LaurentSeries ℂ) (P.coeff i) = HahnSeries.C (P.coeff i) :=
      by
      simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
    rw [map_mul, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_C,
      Algebra.smul_def, hC, aux_sym_5952, show HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ P.natDegree =
        HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ i * HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ (P.natDegree - i)
        by rw [← pow_add, Nat.add_sub_cancel' aux_sym_8526]]
    linear_combination (-(HahnSeries.C (P.coeff i) * HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ i *
      HahnSeries.ofPowerSeries ℤ ℂ h_step_9939 ^ i)) * key
  have hPc : ∀ n : ℤ, (Polynomial.aeval J P).coeff n = if 0 ≤ n + P.natDegree then
      PowerSeries.coeff (n + P.natDegree).toNat B else 0 := fun n => by
    rw [hPJ, power_series_laurent_le_lem_3]
  refine ⟨P, fun k => PowerSeries.coeff k B,
    ⟨P.differentiable.comp_mdifferentiable ha.1, fun τ => ?_⟩, fun n => ?_⟩
  · have hA : AuxNs902 (Function.Periodic.qParam ((1 : ℕ) : ℝ) τ) h_step_9939
        (Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ 1 * aux_sym_10519 τ) := by
      refine ⟨?_, ?_⟩
      · simp only [h_step_17043, PowerSeries.coeff_mk]
        exact norm_of_complex_lem_12 ha τ
      · simp only [h_step_17043, PowerSeries.coeff_mk]
        exact ha.2 τ
    have hBc := AuxNs902.aux_sym_39 (Finset.range (P.natDegree + 1)) fun i _ =>
      ((power_series_of_complex_lem_5 (Function.Periodic.qParam ((1 : ℕ) : ℝ) τ) (P.coeff i)).mul
        ((power_series_of_complex_lem _).pow (P.natDegree - i))).mul (hA.pow i)
    rw [← hB] at hBc
    convert hBc.2 using 1
    beta_reduce
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have aux_sym_8526 : i ≤ P.natDegree := by simp only [Finset.mem_range] at hi; omega
    rw [show Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ P.natDegree =
      Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ (P.natDegree - i) *
        Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ i by rw [← pow_add, Nat.sub_add_cancel aux_sym_8526]]
    ring
  · rw [← h_step_15177, hP n, hPc]
    split_ifs <;> simp

end AuxNs3019
