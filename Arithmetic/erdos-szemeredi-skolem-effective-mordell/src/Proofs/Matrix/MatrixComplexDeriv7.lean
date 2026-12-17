module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero2
public import Proofs.Matrix.MatrixComplexNormLe2
public import Proofs.Matrix.MatrixComplexNorm11
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def aux_sym_7399 (t : auxDef_8359 g → ℂ) (s : ℂ) : optionDef_95 g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * auxDef_10581 g p

private theorem sum_eq_lem_935 (f : auxDef_8359 g → ℝ) :
    ∑ p, auxDef_10581 g p * f p = ∑ j, f (auxDef_12882 j) / 2 := by
  symm
  refine Fintype.sum_of_injective auxDef_12882 (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [auxDef_12882] using congrArg (fun p : auxDef_8359 g => p.1.1) h
  · have aux_sym_8036 : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [auxDef_10581, aux_sym_8036]
  · simp [auxDef_10581, auxDef_12882]
    ring

private theorem complex_sum_eq_lem_82 (m : auxDef_8359 g → ℤ) :
    ∑ p, (m p : ℂ) * (auxDef_10581 g p : ℂ) = (aux_sym_5547 m : ℂ) / 2 := by
  have h : ∑ p, auxDef_10581 g p * (m p : ℝ) = (aux_sym_5547 m : ℝ) / 2 := by
    rw [sum_eq_lem_935, aux_sym_5547, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem complex_sum_le_of_matrix_lem_8 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1503 c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem complex_sum_lem_4 (t : auxDef_8359 g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrixDef_67 (aux_sym_7399 t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (matrixComplexSumDef_14 t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : matrixDef_67 (aux_sym_7399 t s) = matrixComplexSumDef_14 fun p => t p + s * auxDef_10581 g p := rfl
  rw [hb, complex_sum_eq_lem_79, complex_sum_eq_lem_79]
  have h1 : ∀ p, (t p + s * auxDef_10581 g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (auxDef_10581 g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_lem_935]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [auxDef_12882]
  ring

private theorem mem_of_complex_lem_55 {c : ℝ} (hc : 0 < c) {t : auxDef_8359 g → ℂ} (ht : AuxNs1503 c (matrixComplexSumDef_14 t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : aux_sym_7399 t s ∈ aux_sym_1936 g := by
  change AuxNs1421 (matrixComplexSumDef_14 fun p => t p + s * auxDef_10581 g p)
  refine (sum_iff_of_complex_lem _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (matrixDef_67 (aux_sym_7399 t s)).map Complex.im *ᵥ x := by
    rw [complex_sum_lem_4]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := complex_sum_le_of_matrix_lem_8 hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (complex_sum_eq_lem_79 _ x)
  exact key

private theorem complex_exp_eq_lem_20 (M d : ℕ) (m : auxDef_8359 g → ℤ) (t : auxDef_8359 g → ℂ) (s : ℂ) :
    complexDef_264 M d m (aux_sym_7399 t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((aux_sym_5547 m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (auxDef_10581 g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (auxDef_10581 g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [complexDef_264, aux_sym_7399, Option.elim, one_pow, one_mul]
  rw [hsum, complex_sum_eq_lem_82, ← exp_add]
  congr 1
  ring

private theorem norm_exp_le_of_matrix_lem_3 {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : aux_sym_10374 g M) :
    ‖matrixComplexDef_138 M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (exp_sum_of_multiset_lem 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := norm_of_matrix_complex_lem_3 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖auxDef_3497 0 (fun j => n j + b j) * aux_sym_8395 τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : auxDef_3497 (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [auxDef_3497]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, complex_norm_of_matrix_lem_5, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6, matrixComplexMultisetDef_5]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem aux_le_lem_9708 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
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

private theorem exp_le_lem_220 {a b : ℝ} (ha : 0 < a) (aux_sym_989 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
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

private theorem exp_sum_le_lem_6 {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := aux_le_lem_9708 hr0 hr1
  have h_step_12338 : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [h_step_12338]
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
        refine (Finset.sum_le_sum fun k _ => exp_le_lem_220 ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem exp_le_lem_143 {a : ℝ} (ha : 0 < a) :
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

private theorem exp_sum_le_lem_18 {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : aux_sym_10374 g M) :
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
  refine (exp_sum_le_lem_6 ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (exp_le_lem_143 ha).trans ?_
  have aux_sym_514 : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) aux_sym_514 h
  linarith

private theorem log_le_of_complex_norm_lem {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : AuxNs3072 g c M)
    (H : aux_sym_765 g) (B e : ℕ) (S : ℝ) (x₀ : aux_sym_1936 g) (hH : AuxNs3064 ⊤ M H)
    (hB : ∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : AuxNs1503 c (matrixDef_67 x₀.1)) (aux_sym_8036 : H.1 x₀ ≠ 0)
    (aux_sym_8976 : S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (aux_sym_10764 : ∀ (s : ℂ) (hs : aux_sym_7399 (fun p => x₀.1 (some p)) s ∈ aux_sym_1936 g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with h_step_39304
  have hc₀ : 0 < c₀ := by rw [h_step_39304]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ∃ a : aux_sym_10374 g M, c₀ ≤ ‖matrixComplexDef_138 M τ a‖ :=
    matrix_complex_le_lem_18 hM hA
  have h_step_7053 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h_step_366 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have aux_sym_514 : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have h_step_29660 : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have h_step_6812 : 0 < ℓ := by positivity
  set t₀ : auxDef_8359 g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : AuxNs1503 c (matrixComplexSumDef_14 t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → aux_sym_7399 t₀ s ∈ aux_sym_1936 g := fun s hs => mem_of_complex_lem_55 hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (auxDef_8359 g → ℤ) → ℕ, ∀ q, k q = (aux_sym_5547 q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (auxDef_8359 g → ℤ) → ℂ, ∀ q, u q =
      measureIntegralLinearMapDef M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have h_step_46794 : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have h_step_12338 : ∀ s q, measureIntegralLinearMapDef M q.1 q.2 H * complexDef_264 M q.1 q.2 (aux_sym_7399 t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [complex_exp_eq_lem_20, hu, hQ]
    by_cases hq : measureIntegralLinearMapDef M q.1 q.2 H = 0
    · simp [hq]
    have aux_sym_6778 : (B : ℤ) ≤ aux_sym_5547 q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : aux_sym_5547 q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (aux_sym_5547 q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have h_step_50204 : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.norm_of_subfield_complex_lem hM ⟨aux_sym_7399 t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (h_step_12338 s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (h_step_12338 s q).symm
  have aux_sym_1515 : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (h_step_50204 s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have h_step_35009 : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [h_step_35009]; linarith
  have h_step_22640 : 0 < ‖Q s₁‖ := by rw [h_step_46794]; exact Real.exp_pos _
  have h_step_37628 : Real.exp ℓ < ‖Q s₁‖ := by
    rw [h_step_46794, h_step_35009, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have aux_sym_10045 : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((h_step_50204 s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos h_step_22640 B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm aux_sym_10045 (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have h_step_54384 : (⟨aux_sym_7399 t₀ 0, hmem 0 hm0⟩ : aux_sym_1936 g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [aux_sym_7399, ht₀]
  have h_step_17208 : Q 0 = 1 := by rw [hQ]; simp
  have h_step_7558 : H.1 x₀ = f 1 := by
    have h := aux_sym_1515 0 hm0
    rwa [h_step_54384, h_step_17208, one_pow, one_mul] at h
  have h_step_44805 : ‖H.1 x₀‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e := by
    have h := aux_sym_10764 0 (hmem 0 hm0)
    rwa [h_step_54384] at h
  have h_step_49122 : 0 < S := by
    have h_step_41758 : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 aux_sym_8036
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (aux_sym_3115 M a).1 x₀)) e]
  have h_step_38145 : c₀ ≤ ‖fun a => (aux_sym_3115 M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (matrixDef_67 x₀.1) hS
    calc c₀ ≤ ‖matrixComplexDef_138 M (matrixDef_67 x₀.1) a‖ := ha
      _ = ‖(aux_sym_3115 M a).1 x₀‖ := by rw [aux_eq_lem_710, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (aux_sym_3115 M a).1 x₀) a
  have h_step_23708 : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (aux_sym_3115 M a).1 ⟨aux_sym_7399 t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs aux_sym_4074
    have h_step_37854 : 0 ≤ A := zero_le_one.trans h_step_29660
    refine (pi_norm_le_iff_of_nonneg h_step_37854).2 fun a => ?_
    rw [aux_eq_lem_710, show (⟨aux_sym_7399 t₀ s, hmem s hs⟩ : aux_sym_1936 g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (matrixDef_67 (aux_sym_7399 t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [complex_sum_lem_4]
      have h1 := complex_sum_le_of_matrix_lem_8 hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (norm_exp_le_of_matrix_lem_3 hδ (hmem s hs) hY a).trans ?_
    exact exp_sum_le_lem_18 hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 h_step_6812
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball h_step_37628
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with h_step_2211
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, h_step_2211]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self h_step_366]; ring
      rw [h, exp_log hw0]
    have h_step_46083 : s.im = -(c ^ 2 / 2) := by
      rw [h_step_2211]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [h_step_46083]; linarith
    have aux_sym_6589 := aux_sym_1515 s hs
    rw [hQs] at aux_sym_6589
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨aux_sym_7399 t₀ s, hmem s hs⟩‖ := by
          rw [aux_sym_6589, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (aux_sym_3115 M a).1 ⟨aux_sym_7399 t₀ s, hmem s hs⟩‖ ^ e := aux_sym_10764 s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (h_step_23708 s hs h_step_46083.ge) e) h_step_49122.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le h_step_38145 e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := aux_sym_8976
      _ = ‖f 1‖ := by rw [h_step_7558]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have aux_sym_4295 : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos h_step_29660
  have aux_sym_5417 := Real.log_le_log (by positivity) aux_sym_4295
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at aux_sym_5417
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ h_step_6812]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have h_step_28493 := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg h_step_28493 he]

theorem complex_norm_ne_zero_lem_7 {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : AuxNs3072 g c M) : ∃ C : ℝ,
    ∀ (H : aux_sym_765 g) (B e : ℕ) (S : ℝ) (x₀ : aux_sym_1936 g), AuxNs3064 ⊤ M H →
      (∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m H = 0) → x₀.1 none = 1 →
      AuxNs1503 c (matrixDef_67 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : aux_sym_7399 (fun p => x₀.1 (some p)) s ∈ aux_sym_1936 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS aux_sym_8036 aux_sym_8976 aux_sym_10764 =>
    log_le_of_complex_norm_lem hc hM hA H B e S x₀ hH hB hx₀ hS aux_sym_8036 aux_sym_8976 aux_sym_10764⟩

def aux_sym_4217 (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * auxDef_8725 g ^ 2) ^ g) * M ^ 2 * auxDef_8725 g ^ 2 + 1

private theorem log_le_lem_151 (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (auxDef_8725 g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (auxDef_8725 g : ℝ)) ^ 2 / 2)) ≤ (aux_sym_4217 g M : ℝ) := by
  have hD : (0 : ℝ) < auxDef_8725 g := Nat.cast_pos.2 (aux_lt_lem_885 g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (auxDef_8725 g : ℝ)) ^ 2 = 2 * (auxDef_8725 g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (auxDef_8725 g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (auxDef_8725 g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (auxDef_8725 g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (auxDef_8725 g : ℝ) ^ 2) ^ g with hA
  have h_step_54353 : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (auxDef_8725 g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have h_step_22664 : A / (1 / 2) = 2 * A := by ring
  have h_step_46413 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_step_46586 : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_step_11388 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [h_step_22664, abs_of_nonneg h_step_46413]
  have aux_sym_6589 : (aux_sym_4217 g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [aux_sym_4217, hA, hX]
    push_cast
    ring
  rw [aux_sym_6589]
  have h_step_13420 : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) h_step_54353.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right h_step_13420 h_step_54353.le]

theorem complex_norm_ne_zero_lem_10 {g M : ℕ} (hM : 0 < M) (hA : AuxNs3072 g (1 / auxDef_8725 g) M) :
    ∀ (H : aux_sym_765 g) (B e : ℕ) (S : ℝ) (x₀ : aux_sym_1936 g), AuxNs3064 ⊤ M H →
      (∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m H = 0) → x₀.1 none = 1 →
      AuxNs1503 (1 / auxDef_8725 g) (matrixDef_67 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : aux_sym_7399 (fun p => x₀.1 (some p)) s ∈ aux_sym_1936 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ aux_sym_4217 g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS aux_sym_8036 aux_sym_8976 aux_sym_10764 =>
    (log_le_of_complex_norm_lem (one_div_pos.2 (Nat.cast_pos.2 (aux_lt_lem_885 g))) hM hA H B e S x₀ hH hB hx₀ hS aux_sym_8036
      aux_sym_8976 aux_sym_10764).trans (mul_le_mul_of_nonneg_right (log_le_lem_151 g hM) (by positivity))

theorem complex_norm_ne_zero_lem_16 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : aux_sym_765 g) (B e : ℕ) (S : ℝ) (x₀ : aux_sym_1936 g), AuxNs3064 ⊤ M H →
      (∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m H = 0) → x₀.1 none = 1 →
      AuxNs1503 c (matrixDef_67 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : aux_sym_7399 (fun p => x₀.1 (some p)) s ∈ aux_sym_1936 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hc
  exact ⟨M₀, fun M hM aux_sym_7333 => complex_norm_ne_zero_lem_7 hc aux_sym_7333 (h_step_7816 M hM)⟩

end aux_sym_5167.aux_sym_6953
