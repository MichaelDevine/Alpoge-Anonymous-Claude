module
public import Proofs.MvPolynomial.MvpolyMatrixDet71
public import Proofs.Measure.MeasurableMeasureIntegralLe7

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Complex Matrix Real Filter Topology MeasureTheory

variable {g : ℕ}

private lemma prod_lem_51 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_step_12352 := prod_lem_51 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_step_12352 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]
private lemma sum_le_of_matrix_lem_28 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, aux_sym_2099⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := aux_sym_2099 hxS
  have aux_sym_3318 : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := aux_sym_3318.symm

private def complexDef_547 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private lemma aux_eq_lem_12956 (m n : Fin g → ℤ) :
    complexDef_547 (m + n) = complexDef_547 m + complexDef_547 n := by
  funext j
  simp [complexDef_547]

private lemma aux_eq_lem_13077 (m n : Fin g → ℤ) :
    complexDef_547 (m - n) = complexDef_547 m - complexDef_547 n := by
  funext j
  simp [complexDef_547]

private lemma aux_eq_zero_lem_910 : complexDef_547 (0 : Fin g → ℤ) = 0 := by
  funext j
  simp [complexDef_547]

private def complexDef_227 (b : Fin g → Fin 2) : Fin g → ℂ := fun j => ((b j : ℕ) : ℂ) / 2

private lemma aux_eq_zero_lem_1060 : complexDef_227 (0 : Fin g → Fin 2) = 0 := by
  funext j
  simp [complexDef_227]

private def complexDef_264 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (π * I * (complexDef_547 n ⬝ᵥ τ *ᵥ complexDef_547 n) + 2 * π * I * (complexDef_547 n ⬝ᵥ w))

private def matrixComplexSumDef_8 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) : ℂ :=
  ∑' n, complexDef_264 τ w n

private lemma eq_of_matrix_complex_lem_56 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : Fin g → Fin 2) : aux_sym_3667 2 τ z (0, b) = matrixComplexSumDef_8 τ (z + complexDef_227 b) := by
  simp only [aux_sym_3667, matrixComplexSumDef_8, complexDef_264]
  refine tsum_congr fun n => ?_
  simp [complexDef_547, complexDef_227, dotProduct, mul_add, Finset.sum_add_distrib]
  rfl

private lemma complex_norm_eq_of_matrix_lem_10 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (n : Fin g → ℤ) :
    ‖complexDef_264 τ w n‖ = Real.exp (-π * ((fun j => (n j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ
      fun j => (n j : ℝ)) - 2 * π * ∑ j, (n j : ℝ) * (w j).im) := by
  rw [complexDef_264, Complex.norm_exp]
  congr 1
  simp [complexDef_547, dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_of_matrix_complex_lem_9 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (w : Fin g → ℂ) :
    Summable fun n => ‖complexDef_264 τ w n‖ := by
  obtain ⟨lam, aux_sym_6910, hq⟩ := sum_le_of_matrix_lem_28 _ hτ
  have aux_sym_3753 : ∀ j, Summable fun k : ℤ =>
      Real.exp (-π * (k : ℝ) ^ 2 * lam - 2 * π * (k : ℝ) * (w j).im) := by
    intro j
    have h := ((summable_jacobiTheta₂_term_iff (I * (w j).im) (I * lam)).mpr
      (by simpa using aux_sym_6910)).norm
    refine h.congr fun k => ?_
    rw [norm_jacobiTheta₂_term]
    simp
  refine (prod_lem_51 g _ (fun _ _ => (Real.exp_pos _).le) aux_sym_3753).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [complex_norm_eq_of_matrix_lem_10, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (hq fun j => (n j : ℝ)) pi_pos.le
  have e1 : ∑ j, -π * ((n j : ℤ) : ℝ) ^ 2 * lam = -π * lam * ∑ j, ((n j : ℤ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, 2 * π * ((n j : ℤ) : ℝ) * (w j).im =
      2 * π * ∑ j, ((n j : ℤ) : ℝ) * (w j).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_sub_distrib, e1, e2]
  nlinarith

private lemma eq_of_complex_lem_827 (τ : Matrix (Fin g) (Fin g) ℂ) (w v : Fin g → ℂ) (n : Fin g → ℤ) :
    complexDef_264 τ (w + v) n = complexDef_264 τ w n * cexp (2 * π * I * (complexDef_547 n ⬝ᵥ v)) := by
  rw [complexDef_264, complexDef_264, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private lemma complex_sum_lem_17 (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ t : Fin N, cexp (2 * π * I * (m * ((t : ℕ) : ℂ) / N)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have aux_sym_3753 : ∀ t : Fin N,
        cexp (2 * π * I * ((N : ℂ) * (k : ℂ) * ((t : ℕ) : ℂ) / N)) = 1 := by
      intro t
      rw [Complex.exp_eq_one_iff]
      exact ⟨k * t, by push_cast; field_simp⟩
    simp [aux_sym_3753]
  · set ζ := cexp (2 * π * I * (m / N)) with h_step_35449
    have aux_sym_5406 : ∀ t : ℕ, cexp (2 * π * I * (m * (t : ℂ) / N)) = ζ ^ t := by
      intro t
      rw [h_step_35449, ← Complex.exp_nat_mul]
      congr 1
      ring
    have hζ : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h3 : (m : ℂ) / N = k :=
        mul_right_cancel₀ Complex.two_pi_I_ne_zero (by rw [← hk]; ring)
      rw [div_eq_iff hN'] at h3
      exact h ⟨k, by exact_mod_cast h3.trans (mul_comm _ _)⟩
    have h_step_20572 : ζ ^ N = 1 := by
      rw [h_step_35449, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨m, by field_simp⟩
    simp only [aux_sym_5406]
    rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) N, geom_sum_eq hζ, h_step_20572]
    simp

private lemma complex_sum_lem_41 (N : ℕ) (hN : 0 < N) (s : Fin g → ℤ) :
    ∑ r : Fin g → Fin N, cexp (2 * π * I * (complexDef_547 s ⬝ᵥ fun j => ((r j : ℕ) : ℂ) / N)) =
      ∏ j, if (N : ℤ) ∣ s j then (N : ℂ) else 0 := by
  rw [Finset.prod_congr rfl fun j _ => (complex_sum_lem_17 N hN (s j)).symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  simp only [complexDef_547, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def complexProdDef_21 (s : Fin g → ℤ) : ℂ := ∏ j, if (2 : ℤ) ∣ s j then (2 : ℂ) else 0

private lemma sum_eq_lem_321 (s : Fin g → ℤ) :
    ∑ b : Fin g → Fin 2, cexp (2 * π * I * (complexDef_547 s ⬝ᵥ complexDef_227 b)) = complexProdDef_21 s := by
  have h := complex_sum_lem_41 2 two_pos s
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma aux_eq_lem_9591 {s : Fin g → ℤ} (hs : ∀ j, (2 : ℤ) ∣ s j) :
    complexProdDef_21 s = 2 ^ g := by
  simp [complexProdDef_21, hs]

private def auxDef_840 (q : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) :=
  (q.1 + q.2, q.1 - q.2)

private lemma aux_injective_lem_347 : Function.Injective (auxDef_840 (g := g)) := by
  intro q q' h
  simp only [auxDef_840, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · have a := congrFun h1 j
    have b := congrFun h2 j
    simp only [Pi.add_apply, Pi.sub_apply] at a b
    omega

private lemma complex_of_matrix_lem_51 (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ)
    (k l : Fin g → ℤ) :
    complexDef_264 τ x (k + l) * complexDef_264 τ y (k - l) =
      complexDef_264 ((2 : ℂ) • τ) (x + y) k * complexDef_264 ((2 : ℂ) • τ) (x - y) l := by
  simp only [complexDef_264, aux_eq_lem_12956, aux_eq_lem_13077, ← Complex.exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, mulVec_add,
    mulVec_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma complex_of_matrix_lem_49 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef) :
    (((2 : ℂ) • τ).map Complex.im).PosDef := by
  have e : ((2 : ℂ) • τ).map Complex.im = (2 : ℝ) • τ.map Complex.im := by
    ext i j
    simp
  rw [e]
  exact hτ.smul two_pos

private lemma complex_sum_of_matrix_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (x y : Fin g → ℂ) :
    ∑ b : Fin g → Fin 2, aux_sym_3667 2 τ x (0, b) * aux_sym_3667 2 τ y (0, b) =
      2 ^ g * (matrixComplexSumDef_8 ((2 : ℂ) • τ) (x + y) * matrixComplexSumDef_8 ((2 : ℂ) • τ) (x - y)) := by
  have hτ2 := complex_of_matrix_lem_49 hτ
  have hL : ∑ b : Fin g → Fin 2, aux_sym_3667 2 τ x (0, b) * aux_sym_3667 2 τ y (0, b) =
      ∑' p : (Fin g → ℤ) × (Fin g → ℤ),
        complexDef_264 τ x p.1 * complexDef_264 τ y p.2 * complexProdDef_21 (p.1 + p.2) := by
    simp only [eq_of_matrix_complex_lem_56, matrixComplexSumDef_8]
    refine (Finset.sum_congr rfl fun b _ => tsum_mul_tsum_of_summable_norm
      (norm_of_matrix_complex_lem_9 hτ (x + complexDef_227 b))
      (norm_of_matrix_complex_lem_9 hτ (y + complexDef_227 b))).trans ?_
    rw [← Summable.tsum_finsetSum fun b _ => summable_mul_of_summable_norm
      (norm_of_matrix_complex_lem_9 hτ (x + complexDef_227 b))
      (norm_of_matrix_complex_lem_9 hτ (y + complexDef_227 b))]
    refine tsum_congr fun p => ?_
    simp only [eq_of_complex_lem_827]
    rw [← sum_eq_lem_321, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aux_eq_lem_12956, add_dotProduct, mul_add, Complex.exp_add]
    ring
  have hR : 2 ^ g * (matrixComplexSumDef_8 ((2 : ℂ) • τ) (x + y) * matrixComplexSumDef_8 ((2 : ℂ) • τ) (x - y)) =
      ∑' q : (Fin g → ℤ) × (Fin g → ℤ), 2 ^ g *
        (complexDef_264 ((2 : ℂ) • τ) (x + y) q.1 * complexDef_264 ((2 : ℂ) • τ) (x - y) q.2) := by
    rw [matrixComplexSumDef_8, matrixComplexSumDef_8, tsum_mul_tsum_of_summable_norm
      (norm_of_matrix_complex_lem_9 hτ2 _) (norm_of_matrix_complex_lem_9 hτ2 _), tsum_mul_left]
  rw [hL, hR]
  refine (Function.Injective.tsum_eq aux_injective_lem_347
    (f := fun p => complexDef_264 τ x p.1 * complexDef_264 τ y p.2 * complexProdDef_21 (p.1 + p.2))
    ?_).symm.trans (tsum_congr fun q => ?_)
  · intro p hp
    have hp' : complexDef_264 τ x p.1 * complexDef_264 τ y p.2 * complexProdDef_21 (p.1 + p.2) ≠ 0 := hp
    have hC := right_ne_zero_of_mul hp'
    have aux_sym_398 : ∀ j, (2 : ℤ) ∣ p.1 j + p.2 j := fun j => by
      by_contra h
      exact hC (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]))
    refine ⟨(fun j => (p.1 j + p.2 j) / 2, fun j => (p.1 j - p.2 j) / 2), ?_⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    · have := aux_sym_398 j
      simp only [auxDef_840, Pi.add_apply, Pi.sub_apply]
      omega
  · have aux_sym_398 : ∀ j, (2 : ℤ) ∣ (q.1 + q.2 + (q.1 - q.2)) j := fun j =>
      ⟨q.1 j, by simp only [Pi.add_apply, Pi.sub_apply]; ring⟩
    simp only [auxDef_840]
    rw [aux_eq_lem_9591 aux_sym_398, complex_of_matrix_lem_51]
    ring

private lemma ne_zero_of_matrix_complex_lem {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) : ∃ s, matrixComplexSumDef_8 τ s ≠ 0 := by
  by_contra! h
  let f : ℕ → (Fin g → ℤ) → ℂ := fun N n =>
    if ∀ j, ((N + 1 : ℕ) : ℤ) ∣ n j then complexDef_264 τ 0 n else 0
  have aux_sym_6647 : ∀ N, ∑' n, f N n = 0 := by
    intro N
    have hN : 0 < N + 1 := N.succ_pos
    have key : ∑ r : Fin g → Fin (N + 1),
        matrixComplexSumDef_8 τ (fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) =
          ((N + 1 : ℕ) : ℂ) ^ g * ∑' n, f N n := by
      simp only [matrixComplexSumDef_8]
      rw [← Summable.tsum_finsetSum fun r _ => (norm_of_matrix_complex_lem_9 hτ _).of_norm,
        ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have aux_sym_1264 : ∀ r : Fin g → Fin (N + 1),
          complexDef_264 τ (fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) n =
            complexDef_264 τ 0 n * cexp (2 * π * I *
              (complexDef_547 n ⬝ᵥ fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))) := fun r => by
        rw [← eq_of_complex_lem_827, zero_add]
      rw [Finset.sum_congr rfl fun r _ => aux_sym_1264 r, ← Finset.mul_sum, complex_sum_lem_41 (N + 1) hN]
      simp only [f]
      split_ifs with aux_sym_2075
      · have h_step_37375 : ∀ j, (N : ℤ) + 1 ∣ n j := by exact_mod_cast aux_sym_2075
        simp [h_step_37375, mul_comm]
      · obtain ⟨j, hj⟩ := not_forall.mp aux_sym_2075
        have hj' : ¬ (N : ℤ) + 1 ∣ n j := by exact_mod_cast hj
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])]
        simp
    rw [Finset.sum_eq_zero fun r _ => h _] at key
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hN.ne'))
  have hlim : Tendsto (fun N => ∑' n, f N n) atTop
      (𝓝 (∑' n : Fin g → ℤ, if n = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (norm_of_matrix_complex_lem_9 hτ 0) (fun n => ?_)
      (Eventually.of_forall fun N n => ?_)
    · by_cases hn : n = 0
      · subst hn
        have hf : ∀ N, f N 0 = 1 := fun N => by simp [f, complexDef_264, aux_eq_zero_lem_910]
        simp [hf]
      · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
          by_contra! h'
          exact hn (funext h')
        simp only [hn, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (n j).natAbs] with N hN
        have hnd : ¬ ((N + 1 : ℕ) : ℤ) ∣ n j := fun hd => by
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natAbs_dvd_natAbs.mpr hd)
          simp at this
          omega
        have hnot : ¬ ∀ j', ((N + 1 : ℕ) : ℤ) ∣ n j' := fun h' => hnd (h' j)
        simp only [f, hnot, ↓reduceIte]
    · simp only [f]
      split_ifs <;> simp
  rw [tsum_ite_eq] at hlim
  have hconst : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 0) := by
    simp only [aux_sym_6647]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim hconst)

theorem aux_lem_6676 : matrixComplexDef_103 := by
  intro g τ hτ z
  by_contra! h
  have hY : (τ.map Complex.im).PosDef := hτ.2
  have h_step_33477 := complex_of_matrix_lem_49 hY
  have hdiff : Differentiable ℂ fun s => matrixComplexSumDef_8 ((2 : ℂ) • τ) s := by
    have e : (fun s => matrixComplexSumDef_8 ((2 : ℂ) • τ) s) =
        fun s => aux_sym_3667 2 ((2 : ℂ) • τ) s (0, 0) := by
      funext s
      rw [eq_of_matrix_complex_lem_56, aux_eq_zero_lem_1060, add_zero]
    rw [e]
    exact MeasurableMeasureNs59.complex_deriv_lem_25 h_step_33477 (0, 0)
  have h_step_47190 : ∀ y,
      matrixComplexSumDef_8 ((2 : ℂ) • τ) (z + y) * matrixComplexSumDef_8 ((2 : ℂ) • τ) (z - y) = 0 := by
    intro y
    have hs := complex_sum_of_matrix_lem_2 hY z y
    simp only [h, zero_mul, Finset.sum_const_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ two_ne_zero)
  obtain ⟨s, hs⟩ := ne_zero_of_matrix_complex_lem h_step_33477
  have h1 := MeasurableMeasureNs59.ne_zero_of_complex_deriv_lem_6
    (hdiff.comp ((differentiable_const z).add differentiable_id)) ⟨s - z, by simpa using hs⟩
  have h2 := MeasurableMeasureNs59.ne_zero_of_complex_deriv_lem_6
    (hdiff.comp ((differentiable_const z).sub differentiable_id)) ⟨z - s, by simpa using hs⟩
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  exact mul_ne_zero hy1 hy2 (by simpa using h_step_47190 y)

end aux_sym_5167.aux_sym_6953
