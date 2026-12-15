module
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrixPart2

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem torus_fourier_eq_of_matrix_lem_12 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ τ.map Complex.im *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im]

private theorem exp_norm_eq_of_matrix_lem_4 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)))‖ =
      Real.exp (-(Real.pi * (v ⬝ᵥ τ.map Complex.im *ᵥ v))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im]
  rw [torus_fourier_eq_of_matrix_lem_12]
  ring

private def matrixDef_538 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private theorem combinatorics_graph_eq_lem_1884 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    matrixSumDef_22 c n = fun j => ((matrixDef_538 c n j : ℝ) : ℂ) := by
  funext j
  simp [matrixSumDef_22, matrixDef_538]

private theorem exp_norm_eq_of_matrix_lem_22 (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ‖mvpolyPolyDef_486 M P τ c n‖ = ‖eval (matrixSumDef_22 c n) P‖ *
      Real.exp (-(Real.pi * (matrixDef_538 c n ⬝ᵥ τ.map Complex.im *ᵥ matrixDef_538 c n))) := by
  rw [mvpolyPolyDef_486, norm_mul, Complex.exp_add, norm_mul, ← exp_norm_eq_of_matrix_lem_4 τ (matrixDef_538 c n),
    ← combinatorics_graph_eq_lem_1884]
  have h : ‖exp (2 * Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))‖ = 1 := by
    rw [Complex.norm_exp, combinatorics_graph_eq_lem_1884]
    simp [dotProduct, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.div_re,
      Complex.div_im]
  rw [h, mul_one]

private def IsExpAbsLePred (t : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| + 1) ^ 2 * Real.exp (-Real.pi * (t * (m : ℝ) ^ 2 - 2 * t * |(m : ℝ)|))

private theorem combinatorics_graph_le_lem_270 (t : ℝ) (m : ℤ) : 0 ≤ IsExpAbsLePred t m := by
  unfold IsExpAbsLePred
  positivity

private theorem combinatorics_graph_eq_lem_4012 {t : ℝ} (ht : 0 < t) : Summable (IsExpAbsLePred t) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound t ht 0
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound t ht 1
  have h2 := summable_pow_mul_jacobiTheta₂_term_bound t ht 2
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun m => ?_
  simp only [IsExpAbsLePred, Int.cast_abs]
  ring

private theorem prod_eq_lem_244 {β : ℤ → ℝ} (h0 : ∀ m, 0 ≤ β m) (hβ : Summable β) :
    Summable (fun n : Fin g → ℤ => ∏ i, β (n i)) ∧
      ∑' n : Fin g → ℤ, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
  classical
  have key : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : Fin g => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i =>
        Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    calc ∑ n ∈ s, ∏ i, β (n i)
        ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => u, ∏ i, β (n i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => h0 _
      _ = ∏ _i : Fin g, ∑ m ∈ u, β m := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _i : Fin g, ∑' m, β m :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => h0 _)
            fun _ _ => hβ.sum_le_tsum u fun _ _ => h0 _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key,
    Real.tsum_le_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key⟩

private theorem sum_le_of_matrix_lem_56 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsMatrixAbsSumLePred c₀ τ) (x : Fin g → ℝ) :
    c₀ ^ 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  refine le_trans ?_ (hτ.2.2.1 x)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc₀.le
  exact mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)

private theorem prod_le_lem_236 {f : Fin g → ℝ} (hf : ∀ i, 1 ≤ f i) (j : Fin g) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  refine le_mul_of_one_le_right (by linarith [hf j]) ?_
  calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i

private def IsNormAbsProdLePred {M : ℕ} (c : CoreArithmeticNs3768 g M) (P : MvPolynomial (Fin g) ℂ) : Prop :=
  ∀ n : Fin g → ℤ, ‖eval (matrixSumDef_22 c n) P‖ ≤ ∏ i, (|(n i : ℝ)| + 1) ^ 2

private theorem abs_le_lem_400 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (i : Fin g) :
    |matrixDef_538 c n i| ≤ |(n i : ℝ)| + 1 ∧
      (n i : ℝ) ^ 2 - 2 * |(n i : ℝ)| ≤ matrixDef_538 c n i ^ 2 := by
  have ha0 : 0 ≤ ((c.1 i : ℕ) : ℝ) / M := by positivity
  have polynomial_rings_lt_lem_106 : ((c.1 i : ℕ) : ℝ) / M ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (c.1 i).isLt.le) (Nat.cast_nonneg M)
  set a := ((c.1 i : ℕ) : ℝ) / M
  have hr : matrixDef_538 c n i = (n i : ℝ) + a := rfl
  rw [hr]
  refine ⟨(abs_add_le _ _).trans (by rw [abs_of_nonneg ha0]; linarith), ?_⟩
  have h1 := neg_abs_le (n i : ℝ)
  have h2 : -|(n i : ℝ)| * a ≤ (n i : ℝ) * a := mul_le_mul_of_nonneg_right h1 ha0
  have h3 : |(n i : ℝ)| * a ≤ |(n i : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) polynomial_rings_lt_lem_106
  nlinarith [sq_nonneg a]

private theorem prod_eq_lem_462 {M : ℕ} (c : CoreArithmeticNs3768 g M) : IsNormAbsProdLePred c 1 := by
  intro n
  rw [map_one, norm_one]
  calc (1 : ℝ) = ∏ _i : Fin g, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
      nlinarith [abs_nonneg (n i : ℝ)]

private theorem combinatorics_graph_prop_lem_222 {M : ℕ} (c : CoreArithmeticNs3768 g M) (j k : Fin g) :
    IsNormAbsProdLePred c (X j * X k) := by
  intro n
  have hf : ∀ i, 1 ≤ |(n i : ℝ)| + 1 := fun i => by linarith [abs_nonneg (n i : ℝ)]
  rw [map_mul, eval_X, eval_X, norm_mul, combinatorics_graph_eq_lem_1884, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.prod_pow, sq]
  exact mul_le_mul ((abs_le_lem_400 c n j).1.trans (prod_le_lem_236 hf j))
    ((abs_le_lem_400 c n k).1.trans (prod_le_lem_236 hf k)) (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => by linarith [hf i])

private theorem norm_prod_le_of_mvpoly_poly_lem {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsMatrixAbsSumLePred c₀ τ) {c : CoreArithmeticNs3768 g M} {P : MvPolynomial (Fin g) ℂ}
    (hP : IsNormAbsProdLePred c P) (n : Fin g → ℤ) :
    ‖mvpolyPolyDef_486 M P τ c n‖ ≤ ∏ i, IsExpAbsLePred (c₀ ^ 2) (n i) := by
  rw [exp_norm_eq_of_matrix_lem_22]
  simp only [IsExpAbsLePred]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul (hP n) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => by positivity)
  have h1 := sum_le_of_matrix_lem_56 hc₀ hτ (matrixDef_538 c n)
  have h2 : ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) ≤ ∑ i, matrixDef_538 c n i ^ 2 :=
    Finset.sum_le_sum fun i _ => (abs_le_lem_400 c n i).2
  have h3 : ∑ i, -Real.pi * (c₀ ^ 2 * (n i : ℝ) ^ 2 - 2 * c₀ ^ 2 * |(n i : ℝ)|) =
      -Real.pi * c₀ ^ 2 * ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  have hπ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀)]

private theorem norm_sum_le_of_mvpoly_poly_lem_4 {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsMatrixAbsSumLePred c₀ τ) {c : CoreArithmeticNs3768 g M}
    {P : MvPolynomial (Fin g) ℂ} (hP : IsNormAbsProdLePred c P) :
    Summable (mvpolyPolyDef_486 M P τ c) ∧
      ‖mvpolyPolyDef_1416 M P τ c‖ ≤ (∑' m, IsExpAbsLePred (c₀ ^ 2) m) ^ g := by
  obtain ⟨hs, hle⟩ := prod_eq_lem_244 (g := g) (combinatorics_graph_le_lem_270 (c₀ ^ 2))
    (combinatorics_graph_eq_lem_4012 (by positivity))
  have hn : Summable fun n => ‖mvpolyPolyDef_486 M P τ c n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_prod_le_of_mvpoly_poly_lem hc₀ hτ hP) hs
  refine ⟨hn.of_norm, ?_⟩
  calc ‖mvpolyPolyDef_1416 M P τ c‖ ≤ ∑' n, ‖mvpolyPolyDef_486 M P τ c n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : Fin g → ℤ, ∏ i, IsExpAbsLePred (c₀ ^ 2) (n i) :=
      hn.tsum_le_tsum (norm_prod_le_of_mvpoly_poly_lem hc₀ hτ hP) hs
    _ ≤ _ := hle

private theorem det_card_le_of_matrix_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ Fintype.card ι)
    fun σ _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : ι, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem combinatorics_graph_mem_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ matrixAbsDef g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem norm_le_of_matrix_lem_46 (h_step_hyp_58220 : IsMatrixMemPred12) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (M : ℕ) : ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsMatrixAbsSumLePred c₀ τ → ∀ f : Frame g M, ‖matrixDetMatrixDef_8 M τ f‖ ≤ K := by
  refine ⟨(Fintype.card (Option (matrixDef_580 g))).factorial *
    ((∑' m, IsExpAbsLePred (c₀ ^ 2) m) ^ g) ^ Fintype.card (Option (matrixDef_580 g)),
    fun τ hτ h_step_hyp_26672 f => det_card_le_of_matrix_lem_8 _ fun s t => ?_⟩
  cases t with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    rw [(h_step_hyp_58220 g M τ (f s)).1]
    exact (norm_sum_le_of_mvpoly_poly_lem_4 hc₀ h_step_hyp_26672 (prod_eq_lem_462 _)).2
  | some p =>
    simp only [Matrix.of_apply, Option.elim_some]
    rw [(h_step_hyp_58220 g M τ (f s)).2 (combinatorics_graph_mem_of_matrix_lem hτ) p]
    exact (norm_sum_le_of_mvpoly_poly_lem_4 hc₀ h_step_hyp_26672 (combinatorics_graph_prop_lem_222 _ _ _)).2

private theorem combinatorics_graph_dvd_of_sum_lem_4 {M : ℕ} (hM : M ≠ 0) (l : ℤ) :
    ∑ b : Fin M, exp (2 * Real.pi * I * ((l : ℂ) * (((b : ℕ) : ℂ) / M))) =
      if (M : ℤ) ∣ l then (M : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  set ζ := exp (2 * Real.pi * I / M) with h_diff_hyp_8
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℂ) / M))) = (ζ ^ l) ^ b := fun b => by
    rw [h_diff_hyp_8, ← exp_int_mul, ← exp_nat_mul]
    congr 1
    ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ M = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hζ.pow_eq_one, _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem sum_dvd_lem_16 {M : ℕ} (hM : M ≠ 0) (l : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (l j : ℂ) * (((b j : ℕ) : ℂ) / M)) =
      if ∀ j, (M : ℤ) ∣ l j then (M : ℂ) ^ g else 0 := by
  simp only [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_sum fun j (b : Fin M) =>
    exp (2 * Real.pi * I * ((l j : ℂ) * (((b : ℕ) : ℂ) / M)))]
  simp only [combinatorics_graph_dvd_of_sum_lem_4 hM]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem combinatorics_graph_eq_of_matrix_sum_lem_4 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hsum : ∀ c : CoreArithmeticNs3768 g M, Summable (mvpolyPolyDef_486 M 1 τ c)) :
    ∑ b : Fin g → Fin M, mvpolyPolyDef_1416 M 1 τ ((fun _ => ⟨0, hM⟩), b) =
      (M : ℂ) ^ g * ∑' k : Fin g → ℤ, exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
  set T : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ))) with hT
  set F : (Fin g → ℤ) → ℂ := fun n =>
    if ∀ j, (M : ℤ) ∣ n j then (M : ℂ) ^ g * T n else 0 with hF
  have hi : Function.Injective fun (k : Fin g → ℤ) j => (M : ℤ) * k j := fun k k' h =>
    funext fun j => mul_left_cancel₀ (by exact_mod_cast hM.ne') (congrFun h j)
  have h1 : ∀ n, ∑ b : Fin g → Fin M, mvpolyPolyDef_486 M 1 τ ((fun _ => ⟨0, hM⟩), b) n = F n := by
    intro n
    have e : ∀ b : Fin g → Fin M, mvpolyPolyDef_486 M 1 τ ((fun _ => ⟨0, hM⟩), b) n =
        T n * exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M)) := by
      intro b
      have hs : matrixSumDef_22 ((fun _ => ⟨0, hM⟩), b) n = fun j => (n j : ℂ) := by
        funext j
        simp [matrixSumDef_22]
      simp only [mvpolyPolyDef_486, hs, map_one, one_mul, hT, ← Complex.exp_add]
      simp [dotProduct]
    simp only [e, ← Finset.mul_sum, sum_dvd_lem_16 hM.ne' n, hF]
    split_ifs <;> ring
  have h2 : Function.support F ⊆ Set.range fun (k : Fin g → ℤ) j => (M : ℤ) * k j := by
    intro n hn
    have h : ∀ j, (M : ℤ) ∣ n j := by
      by_contra h
      exact hn (by simp [hF, h])
    choose k hk using h
    exact ⟨k, funext fun j => (hk j).symm⟩
  calc ∑ b : Fin g → Fin M, mvpolyPolyDef_1416 M 1 τ ((fun _ => ⟨0, hM⟩), b)
      = ∑' n, ∑ b : Fin g → Fin M, mvpolyPolyDef_486 M 1 τ ((fun _ => ⟨0, hM⟩), b) n := by
        simp only [mvpolyPolyDef_1416]
        exact (Summable.tsum_finsetSum fun b _ => hsum _).symm
    _ = ∑' n, F n := tsum_congr h1
    _ = ∑' k : Fin g → ℤ, F fun j => (M : ℤ) * k j := (hi.tsum_eq h2).symm
    _ = ∑' k : Fin g → ℤ, (M : ℂ) ^ g * exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
        refine tsum_congr fun k => ?_
        have hd : ∀ j, (M : ℤ) ∣ (M : ℤ) * k j := fun j => Dvd.intro _ rfl
        simp only [hF, hd, implies_true, ↓reduceIte, hT]
        push_cast
        rfl
    _ = _ := tsum_mul_left

private theorem combinatorics_graph_prop_of_matrix_lem_16 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (h_step_hyp_26672 : IsMatrixAbsSumLePred c₀ τ) :
    CombinatoricsGraphNs252 c₀ (1 / c₀) (τ.map Complex.im) := by
  refine ⟨?_, fun i j => ?_, h_step_hyp_26672.2.2.1, h_step_hyp_26672.1⟩
  · ext i j
    simp [hτ.1.apply i j]
  · have h := h_step_hyp_26672.2.1 i j
    simp only [Matrix.map_apply]
    rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact h

private theorem norm_le_of_matrix_lem_2 (h_step_hyp_58220 : IsMatrixMemPred12) (h_step_hyp_56438 : IsMvpolyPolyMatrixExistsPred36) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ M₁ : ℕ, ∀ M : ℕ, 0 < M → M₁ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      Siegel τ → IsMatrixAbsSumLePred c₀ τ → ∃ c : CoreArithmeticNs3768 g M, 1 / 2 ≤ ‖matrixDef_668 M τ c‖ := by
  obtain ⟨N₀, K, κ, hκ, hD⟩ := h_step_hyp_56438 g 0 c₀ (1 / c₀) 0 hc₀
  have hlim : Tendsto (fun M : ℕ => K * Real.exp (-κ * M)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    simpa using h.const_mul K
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (matrix_linear_eq_of_mvpoly_poly_lem_12.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀))
  refine ⟨M₁, fun M hM h_le_hyp_6316 τ hτ h_step_hyp_26672 => ?_⟩
  obtain ⟨h_step_hyp_47216, hN⟩ := hM₁ M h_le_hyp_6316
  set Y := τ.map Complex.im
  obtain ⟨hs, hb⟩ := hD M hN Y (combinatorics_graph_prop_of_matrix_lem_16 hc₀ hτ h_step_hyp_26672) 0 (by simp) 1 (by simp)
  set D : (Fin g → ℤ) → ℝ := fun k =>
    ‖MvPolynomial.eval (fun i => (matrixDef_408 0 M k i : ℂ)) (1 : MvPolynomial (Fin g) ℂ)‖ *
      Real.exp (-Real.pi * (matrixDef_408 0 M k ⬝ᵥ Y *ᵥ matrixDef_408 0 M k)) with h_step_hyp_8568
  set S : (Fin g → ℤ) → ℂ := fun k =>
    exp (Real.pi * I * ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) with hS
  have hnorm : ∀ k, ‖S k‖ = D k := by
    intro k
    have e : (fun j => (M : ℂ) * k j) = fun j => ((matrixDef_408 0 M k j : ℝ) : ℂ) := by
      funext j
      simp [matrixDef_408]
    simp only [hS, h_step_hyp_8568, e, exp_norm_eq_of_matrix_lem_4, map_one, norm_one, one_mul, neg_mul]
    rfl
  have h_mem_hyp_4196 : Summable S := Summable.of_norm (hs.congr fun k => (hnorm k).symm)
  have h_step_hyp_58522 : ∀ k : Fin g → ℤ, ‖(if k = 0 then 0 else S k)‖ = if k = 0 then 0 else D k := by
    intro k
    split_ifs <;> simp [hnorm]
  have h_exists_hyp_264 : ∀ k, 0 ≤ D k := fun k => by rw [← hnorm]; exact norm_nonneg _
  have h_step_hyp_62004 : Summable fun k : Fin g → ℤ => ‖(if k = 0 then 0 else S k)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [h_step_hyp_58522]
    split_ifs
    · exact h_exists_hyp_264 k
    · exact le_rfl
  have hcoeff : ∑ m ∈ (1 : MvPolynomial (Fin g) ℂ).support, ‖(1 : MvPolynomial (Fin g) ℂ).coeff m‖
      = 1 := by
    rw [MvPolynomial.support_one]
    simp
  have hE : ‖∑' k : Fin g → ℤ, (if k = 0 then 0 else S k)‖ ≤ K * Real.exp (-κ * M) := by
    refine (norm_tsum_le_tsum_norm h_step_hyp_62004).trans ?_
    simp only [h_step_hyp_58522]
    refine hb.trans (le_of_eq ?_)
    rw [hcoeff]
    simp
  have hS0 : S 0 = 1 := by simp [hS]
  have hsum : ‖∑' k, S k‖ ≥ 1 / 2 := by
    rw [h_mem_hyp_4196.tsum_eq_add_tsum_ite 0, hS0]
    have := norm_sub_norm_le (1 : ℂ) (-∑' k : Fin g → ℤ, (if k = 0 then 0 else S k))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h_abs_hyp_36 : ∀ c : CoreArithmeticNs3768 g M, Summable (mvpolyPolyDef_486 M 1 τ c) := fun c =>
    (norm_sum_le_of_mvpoly_poly_lem_4 hc₀ h_step_hyp_26672 (prod_eq_lem_462 c)).1
  have hav := combinatorics_graph_eq_of_matrix_sum_lem_4 hM h_abs_hyp_36
  have : Nonempty (Fin g → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ‖∑ b : Fin g → Fin M, mvpolyPolyDef_1416 M 1 τ ((fun _ => ⟨0, hM⟩), b)‖ <
      (M : ℝ) ^ g * (1 / 2) := by
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ b : Fin g → Fin M, ‖mvpolyPolyDef_1416 M 1 τ ((fun _ => ⟨0, hM⟩), b)‖
        < ∑ _b : Fin g → Fin M, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => by
            rw [← (h_step_hyp_58220 g M τ _).1]
            exact hcon _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  rw [hav, norm_mul, norm_pow, Complex.norm_natCast] at hlt
  have hMg : 0 < (M : ℝ) ^ g := by positivity
  nlinarith

theorem combinatorics_graph_eq_lem_2376 : IsPolynomialRingsEqPred246 := by
  intro h_step_hyp_7114 hSA hSR h_step_hyp_56438 h_step_hyp_58220 g
  obtain ⟨c₀, hc₀, h_step_hyp_26672⟩ := hSR g
  obtain ⟨M₁, hM₁⟩ := norm_le_of_matrix_lem_2 (g := g) h_step_hyp_58220 h_step_hyp_56438 hc₀
  refine ⟨2 * (M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h2 : 2 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_le_hyp_6316 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨K₃, hK₃⟩ := norm_le_of_matrix_lem_46 (g := g) h_step_hyp_58220 hc₀ M
  refine ⟨max K₃ 0 * 2 ^ abelianHeightsDef_282 g, fun τ hτ f' => ?_⟩
  obtain ⟨γ, hγ, h_step_hyp_59380⟩ := h_step_hyp_26672 τ hτ
  obtain ⟨hunit, h_step_hyp_17702, -⟩ := hSA g γ hγ τ hτ
  obtain ⟨σ, ζ, hζ, H⟩ := h_step_hyp_7114 g M h2 hM γ hγ
  obtain ⟨h, hh, hθ, hW⟩ := H τ hτ
  obtain ⟨c, hc⟩ := hM₁ M hM h_le_hyp_6316 _ h_step_hyp_17702 h_step_hyp_59380
  refine ⟨σ c, ?_⟩
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rintro rfl
    exact hunit.ne_zero (by rw [← hh]; simp)
  have h_eq_hyp_7034 := hW fun s => σ.symm (f' s)
  simp only [Equiv.apply_symm_apply] at h_eq_hyp_7034
  have mvpoly_poly_tot_deg_le_lem_206 : ‖∏ s, ζ (σ.symm (f' s))‖ = 1 := by
    rw [norm_prod]
    simp [hζ]
  have h_step_hyp_54628 : ‖matrixDetMatrixDef_8 M (matrixMatrixDef_50 γ τ) fun s => σ.symm (f' s)‖ =
      ‖h‖ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ f'‖ := by
    rw [h_eq_hyp_7034, norm_mul, norm_mul, norm_pow, mvpoly_poly_tot_deg_le_lem_206, mul_one]
  have h_norm_hyp_72 : ‖matrixDef_668 M (matrixMatrixDef_50 γ τ) c‖ = ‖h‖ * ‖matrixDef_668 M τ (σ c)‖ := by
    rw [hθ c, norm_mul, norm_mul, hζ, mul_one]
  have hbound := hK₃ _ h_step_hyp_17702 h_step_hyp_59380 fun s => σ.symm (f' s)
  have hpos : 0 < ‖h‖ ^ abelianHeightsDef_282 g := pow_pos (norm_pos_iff.2 infPlaceFinPlaceDiscrDef) _
  have matrix_linear_le_lem_796 : 1 ≤ 2 ^ abelianHeightsDef_282 g *
      ‖matrixDef_668 M (matrixMatrixDef_50 γ τ) c‖ ^ abelianHeightsDef_282 g := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have key : ‖h‖ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ f'‖ ≤
      ‖h‖ ^ abelianHeightsDef_282 g * (max K₃ 0 * 2 ^ abelianHeightsDef_282 g *
        ‖matrixDef_668 M τ (σ c)‖ ^ abelianHeightsDef_282 g) := by
    rw [← h_step_hyp_54628]
    calc _ ≤ max K₃ 0 := hbound.trans (le_max_left _ _)
      _ = max K₃ 0 * 1 := (mul_one _).symm
      _ ≤ max K₃ 0 * (2 ^ abelianHeightsDef_282 g *
          ‖matrixDef_668 M (matrixMatrixDef_50 γ τ) c‖ ^ abelianHeightsDef_282 g) :=
        mul_le_mul_of_nonneg_left matrix_linear_le_lem_796 (le_max_right _ _)
      _ = _ := by
        rw [h_norm_hyp_72, mul_pow]
        ring
  exact le_of_mul_le_mul_left key hpos

end Arithmetic2.AbelianHeights
