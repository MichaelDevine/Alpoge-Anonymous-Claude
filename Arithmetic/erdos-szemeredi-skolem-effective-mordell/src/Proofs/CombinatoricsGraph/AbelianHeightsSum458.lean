module
public import Proofs.ConvexMeasure.AbelianHeightsIntegralEqZero
public import Proofs.CoreArithmetic.AbelianHeightsNormLeMatrix
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph674
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def sumDef_458 (t : matrixDef_580 g → ℂ) (s : ℂ) : matrixDef_596 g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * matrixLinearDef_1214 g p

private theorem sum_eq_lem_2604 (f : matrixDef_580 g → ℝ) :
    ∑ p, matrixLinearDef_1214 g p * f p = ∑ j, f (artinGaloisDef_1484 j) / 2 := by
  symm
  refine Fintype.sum_of_injective artinGaloisDef_1484 (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [artinGaloisDef_1484] using congrArg (fun p : matrixDef_580 g => p.1.1) h
  · have coeff_ne_zero_of_val_lem : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [matrixLinearDef_1214, coeff_ne_zero_of_val_lem]
  · simp [matrixLinearDef_1214, artinGaloisDef_1484]
    ring

private theorem sum_eq_lem_2216 (m : matrixDef_580 g → ℤ) :
    ∑ p, (m p : ℂ) * (matrixLinearDef_1214 g p : ℂ) = (sumDef_322 m : ℂ) / 2 := by
  have h : ∑ p, matrixLinearDef_1214 g p * (m p : ℝ) = (sumDef_322 m : ℝ) / 2 := by
    rw [sum_eq_lem_2604, sumDef_322, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem sum_le_of_matrix_lem_32 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : CombinatoricsGraphNs200 c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem sum_eq_lem_166 (t : matrixDef_580 g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrixDef_182 (sumDef_458 t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (IsMatrixSumLePred2 t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : matrixDef_182 (sumDef_458 t s) = IsMatrixSumLePred2 fun p => t p + s * matrixLinearDef_1214 g p := rfl
  rw [hb, sum_eq_lem_2114, sum_eq_lem_2114]
  have h1 : ∀ p, (t p + s * matrixLinearDef_1214 g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (matrixLinearDef_1214 g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_lem_2604]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [artinGaloisDef_1484]
  ring

private theorem combinatorics_graph_mem_lem_120 {c : ℝ} (hc : 0 < c) {t : matrixDef_580 g → ℂ} (ht : CombinatoricsGraphNs200 c (IsMatrixSumLePred2 t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : sumDef_458 t s ∈ absDef_104 g := by
  change Siegel (IsMatrixSumLePred2 fun p => t p + s * matrixLinearDef_1214 g p)
  refine (sum_ne_zero_lem_38 _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (matrixDef_182 (sumDef_458 t s)).map Complex.im *ᵥ x := by
    rw [sum_eq_lem_166]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := sum_le_of_matrix_lem_32 hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (sum_eq_lem_2114 _ x)
  exact key

private theorem sum_eq_lem_1342 (M d : ℕ) (m : matrixDef_580 g → ℤ) (t : matrixDef_580 g → ℂ) (s : ℂ) :
    sumDef_284 M d m (sumDef_458 t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((sumDef_322 m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (matrixLinearDef_1214 g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (matrixLinearDef_1214 g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [sumDef_284, sumDef_458, Option.elim, one_pow, one_mul]
  rw [hsum, sum_eq_lem_2216, ← exp_add]
  congr 1
  ring

private theorem exp_sum_prop_of_matrix_lem {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : CoreArithmeticNs3768 g M) :
    ‖matrixDef_668 M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (exp_abs_sum_eq_lem_4 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := norm_eq_of_matrix_lem_6 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖matrixDef_272 0 (fun j => n j + b j) * matrixDef_738 τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : matrixDef_272 (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [matrixDef_272]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, exp_norm_eq_of_matrix_lem_22, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, matrixDef_900, matrixSumMatrixDef_30]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem has_sum_le_lem_2 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if 0 ≤ n then r ^ n.toNat else r ^ (-n - 1).toNat) (2 * (1 - r)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    simp
  · convert hg using 1
    funext k
    have hk : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [hk, ↓reduceIte]
    congr 1
    omega

private theorem exp_le_lem_426 {a b : ℝ} (ha : 0 < a) (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
    Real.exp (-a * (b + n) ^ 2) ≤
      if 0 ≤ n then Real.exp (-a) ^ n.toNat else Real.exp (-a) ^ (-n - 1).toNat := by
  have key : ∀ k : ℕ, (k : ℝ) ≤ |b + n| → Real.exp (-a * (b + n) ^ 2) ≤ Real.exp (-a) ^ k := by
    intro k hk
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : (k : ℝ) ^ 2 ≤ (b + n) ^ 2 := by
      rw [← sq_abs (b + n)]
      exact pow_le_pow_left₀ k.cast_nonneg hk 2
    nlinarith
  split_ifs with hn
  · refine key _ ?_
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc, abs_of_nonneg (by linarith)]
    linarith
  · refine key _ ?_
    have hn' : n ≤ -1 := by omega
    have hc : (((-n - 1).toNat : ℕ) : ℝ) = -n - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega)
      exact_mod_cast h
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [hc, abs_of_nonpos (by linarith)]
    linarith

private theorem exp_sum_le_lem_10 {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := has_sum_le_lem_2 hr0 hr1
  have h_abs_hyp_36 : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [h_abs_hyp_36]
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := s.biUnion fun n => Finset.univ.image n with hT
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    exact fun j => Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  calc ∑ n ∈ s, ∏ j, Real.exp (-a * (b j + n j) ^ 2)
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), ∏ j, Real.exp (-a * (b j + n j) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ j, ∑ k ∈ T, Real.exp (-a * (b j + k) ^ 2) :=
        (Finset.prod_univ_sum (fun _ => T) fun j k => Real.exp (-a * (b j + k) ^ 2)).symm
    _ ≤ ∏ _j : Fin g, 2 * (1 - Real.exp (-a))⁻¹ := by
        gcongr with j
        refine (Finset.sum_le_sum fun k _ => exp_le_lem_426 ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem exp_le_lem_268 {a : ℝ} (ha : 0 < a) :
    2 * (1 - Real.exp (-a))⁻¹ ≤ 2 + 2 / a := by
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have h := Real.add_one_le_exp a
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-a)]
  have hpos : 0 < 1 - Real.exp (-a) := by nlinarith [Real.exp_pos (-a)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have h3 : (2 + 2 / a) * (1 - Real.exp (-a)) = 2 + 2 * (1 - Real.exp (-a) * (1 + a)) / a := by
    field_simp
    ring
  have h4 : 0 ≤ 2 * (1 - Real.exp (-a) * (1 + a)) / a := div_nonneg (by linarith) ha.le
  rw [h3]
  linarith

private theorem exp_sum_le_lem_38 {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : CoreArithmeticNs3768 g M) :
    ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * (c ^ 2 / 2)) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) ≤
      (2 + 2 / c ^ 2) ^ g := by
  have ha : 0 < Real.pi * (c ^ 2 / 2) := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ j, 0 ≤ ((a.1 j : ℕ) : ℝ) / M ∧ ((a.1 j : ℕ) : ℝ) / M ≤ 1 := by
    intro j
    refine ⟨by positivity, (div_le_one hMr).2 ?_⟩
    exact_mod_cast (a.1 j).isLt.le
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 / 2))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr : 0 ≤ 2 * (1 - Real.exp (-(Real.pi * (c ^ 2 / 2))))⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2 hr1.le))
  refine (exp_sum_le_lem_10 ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (exp_le_lem_268 ha).trans ?_
  have norm_le_lem_26 : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) norm_le_lem_26 h
  linarith

private theorem combinatorics_graph_prop_of_norm_lem_2 {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : CombinatoricsGraphNs476 g c M)
    (H : combinatoricsGraphDef_64 g) (B e : ℕ) (S : ℝ) (x₀ : absDef_104 g) (hH : ConvexMeasureNs942 ⊤ M H)
    (hB : ∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : CombinatoricsGraphNs200 c (matrixDef_182 x₀.1)) (coeff_ne_zero_of_val_lem : H.1 x₀ ≠ 0)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (mvpoly_poly_ideal_exists_lem_42 : ∀ (s : ℂ) (hs : sumDef_458 (fun p => x₀.1 (some p)) s ∈ absDef_104 g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with h_step_hyp_44500
  have hc₀ : 0 < c₀ := by rw [h_step_hyp_44500]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → ∃ a : CoreArithmeticNs3768 g M, c₀ ≤ ‖matrixDef_668 M τ a‖ :=
    norm_le_of_matrix_lem_36 hM hA
  have h_lt_hyp_276 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h_le_hyp_88 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have norm_le_lem_26 : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have h_le_hyp_8264 : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have h_step_hyp_7750 : 0 < ℓ := by positivity
  set t₀ : matrixDef_580 g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : CombinatoricsGraphNs200 c (IsMatrixSumLePred2 t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → sumDef_458 t₀ s ∈ absDef_104 g := fun s hs => combinatorics_graph_mem_lem_120 hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (matrixDef_580 g → ℤ) → ℕ, ∀ q, k q = (sumDef_322 q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (matrixDef_580 g → ℤ) → ℂ, ∀ q, u q =
      matrixLinearDef_1414 M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have h_norm_hyp_140 : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have h_abs_hyp_36 : ∀ s q, matrixLinearDef_1414 M q.1 q.2 H * sumDef_284 M q.1 q.2 (sumDef_458 t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [sum_eq_lem_1342, hu, hQ]
    by_cases hq : matrixLinearDef_1414 M q.1 q.2 H = 0
    · simp [hq]
    have matrix_linear_mem_lem_1702 : (B : ℤ) ≤ sumDef_322 q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : sumDef_322 q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (sumDef_322 q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have h_step_hyp_56708 : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.norm_eq_of_has_sum_lem_2 hM ⟨sumDef_458 t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (h_abs_hyp_36 s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (h_abs_hyp_36 s q).symm
  have zmodDef_48 : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (h_step_hyp_56708 s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have h_step_hyp_39648 : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [h_step_hyp_39648]; linarith
  have h_lt_hyp_894 : 0 < ‖Q s₁‖ := by rw [h_norm_hyp_140]; exact Real.exp_pos _
  have h_exp_norm_lt_hyp : Real.exp ℓ < ‖Q s₁‖ := by
    rw [h_norm_hyp_140, h_step_hyp_39648, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have artin_galois_eq_lem_9628 : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((h_step_hyp_56708 s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos h_lt_hyp_894 B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm artin_galois_eq_lem_9628 (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have h_eq_hyp_9532 : (⟨sumDef_458 t₀ 0, hmem 0 hm0⟩ : absDef_104 g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [sumDef_458, ht₀]
  have h_ne_zero_hyp_604 : Q 0 = 1 := by rw [hQ]; simp
  have h_step_hyp_8582 : H.1 x₀ = f 1 := by
    have h := zmodDef_48 0 hm0
    rwa [h_eq_hyp_9532, h_ne_zero_hyp_604, one_pow, one_mul] at h
  have h_norm_le_hyp_134 : ‖H.1 x₀‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e := by
    have h := mvpoly_poly_ideal_exists_lem_42 0 (hmem 0 hm0)
    rwa [h_eq_hyp_9532] at h
  have h_lt_hyp_2038 : 0 < S := by
    have h_norm_lt_hyp_74 : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 coeff_ne_zero_of_val_lem
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (matrixSumMatrixDef_10 M a).1 x₀)) e]
  have h_norm_le_hyp_122 : c₀ ≤ ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (matrixDef_182 x₀.1) hS
    calc c₀ ≤ ‖matrixDef_668 M (matrixDef_182 x₀.1) a‖ := ha
      _ = ‖(matrixSumMatrixDef_10 M a).1 x₀‖ := by rw [combinatorics_graph_eq_lem_210, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (matrixSumMatrixDef_10 M a).1 x₀) a
  have h_step_hyp_26816 : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨sumDef_458 t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs det_eq_lem_132
    have h_ne_zero_hyp_1368 : 0 ≤ A := zero_le_one.trans h_le_hyp_8264
    refine (pi_norm_le_iff_of_nonneg h_ne_zero_hyp_1368).2 fun a => ?_
    rw [combinatorics_graph_eq_lem_210, show (⟨sumDef_458 t₀ s, hmem s hs⟩ : absDef_104 g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (matrixDef_182 (sumDef_458 t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [sum_eq_lem_166]
      have h1 := sum_le_of_matrix_lem_32 hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (exp_sum_prop_of_matrix_lem hδ (hmem s hs) hY a).trans ?_
    exact exp_sum_le_lem_38 hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 h_step_hyp_7750
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball h_exp_norm_lt_hyp
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with h_step_hyp_2560
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, h_step_hyp_2560]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self h_le_hyp_88]; ring
      rw [h, exp_log hw0]
    have h_step_hyp_52034 : s.im = -(c ^ 2 / 2) := by
      rw [h_step_hyp_2560]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [h_step_hyp_52034]; linarith
    have core_arithmetic_eq_lem_15176 := zmodDef_48 s hs
    rw [hQs] at core_arithmetic_eq_lem_15176
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨sumDef_458 t₀ s, hmem s hs⟩‖ := by
          rw [core_arithmetic_eq_lem_15176, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨sumDef_458 t₀ s, hmem s hs⟩‖ ^ e := mvpoly_poly_ideal_exists_lem_42 s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_26816 s hs h_step_hyp_52034.ge) e) h_lt_hyp_2038.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le h_norm_le_hyp_122 e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ = ‖f 1‖ := by rw [h_step_hyp_8582]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have core_arithmetic_eq_of_matrix_lem_356 : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos h_le_hyp_8264
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) core_arithmetic_eq_of_matrix_lem_356
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at diff_on_diff_exists_lem_8
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ h_step_hyp_7750]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have h_log_eq_hyp_14 := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg h_log_eq_hyp_14 he]

theorem norm_ne_zero_lem_28 {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : CombinatoricsGraphNs476 g c M) : ∃ C : ℝ,
    ∀ (H : combinatoricsGraphDef_64 g) (B e : ℕ) (S : ℝ) (x₀ : absDef_104 g), ConvexMeasureNs942 ⊤ M H →
      (∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m H = 0) → x₀.1 none = 1 →
      CombinatoricsGraphNs200 c (matrixDef_182 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : sumDef_458 (fun p => x₀.1 (some p)) s ∈ absDef_104 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS coeff_ne_zero_of_val_lem polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 =>
    combinatorics_graph_prop_of_norm_lem_2 hc hM hA H B e S x₀ hH hB hx₀ hS coeff_ne_zero_of_val_lem polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42⟩

def IsLogAbsLePred (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * combinatoricsGraphDef_442 g ^ 2) ^ g) * M ^ 2 * combinatoricsGraphDef_442 g ^ 2 + 1

private theorem log_abs_le_lem_36 (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (combinatoricsGraphDef_442 g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (combinatoricsGraphDef_442 g : ℝ)) ^ 2 / 2)) ≤ (IsLogAbsLePred g M : ℝ) := by
  have hD : (0 : ℝ) < combinatoricsGraphDef_442 g := Nat.cast_pos.2 (combinatorics_graph_le_lem_2084 g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (combinatoricsGraphDef_442 g : ℝ)) ^ 2 = 2 * (combinatoricsGraphDef_442 g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (combinatoricsGraphDef_442 g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (combinatoricsGraphDef_442 g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (combinatoricsGraphDef_442 g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (combinatoricsGraphDef_442 g : ℝ) ^ 2) ^ g with hA
  have h_step_hyp_61424 : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (combinatoricsGraphDef_442 g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have h_step_hyp_25644 : A / (1 / 2) = 2 * A := by ring
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_1004 : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [h_step_hyp_25644, abs_of_nonneg h_log_le_hyp_998]
  have core_arithmetic_eq_lem_15176 : (IsLogAbsLePred g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [IsLogAbsLePred, hA, hX]
    push_cast
    ring
  rw [core_arithmetic_eq_lem_15176]
  have h_step_hyp_15192 : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) h_step_hyp_61424.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right h_step_hyp_15192 h_step_hyp_61424.le]

theorem norm_ne_zero_lem_34 {g M : ℕ} (hM : 0 < M) (hA : CombinatoricsGraphNs476 g (1 / combinatoricsGraphDef_442 g) M) :
    ∀ (H : combinatoricsGraphDef_64 g) (B e : ℕ) (S : ℝ) (x₀ : absDef_104 g), ConvexMeasureNs942 ⊤ M H →
      (∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m H = 0) → x₀.1 none = 1 →
      CombinatoricsGraphNs200 (1 / combinatoricsGraphDef_442 g) (matrixDef_182 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : sumDef_458 (fun p => x₀.1 (some p)) s ∈ absDef_104 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ IsLogAbsLePred g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS coeff_ne_zero_of_val_lem polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 =>
    (combinatorics_graph_prop_of_norm_lem_2 (one_div_pos.2 (Nat.cast_pos.2 (combinatorics_graph_le_lem_2084 g))) hM hA H B e S x₀ hH hB hx₀ hS coeff_ne_zero_of_val_lem
      polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42).trans (mul_le_mul_of_nonneg_right (log_abs_le_lem_36 g hM) (by positivity))

theorem norm_ne_zero_lem_84 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : combinatoricsGraphDef_64 g) (B e : ℕ) (S : ℝ) (x₀ : absDef_104 g), ConvexMeasureNs942 ⊤ M H →
      (∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m H = 0) → x₀.1 none = 1 →
      CombinatoricsGraphNs200 c (matrixDef_182 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : sumDef_458 (fun p => x₀.1 (some p)) s ∈ absDef_104 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_4414 g hc
  exact ⟨M₀, fun M hM prop_fld_1538 => norm_ne_zero_lem_28 hc prop_fld_1538 (h_step_hyp_8892 M hM)⟩

end Arithmetic2.AbelianHeights
