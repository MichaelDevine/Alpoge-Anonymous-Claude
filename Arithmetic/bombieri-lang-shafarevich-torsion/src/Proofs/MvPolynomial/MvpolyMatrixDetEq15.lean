module
public import Proofs.Integration.IntegralMvpolyMatrix

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem complex_lem_367 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ τ.map Complex.im *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im]

private theorem complex_norm_of_matrix_lem (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)))‖ =
      Real.exp (-(Real.pi * (v ⬝ᵥ τ.map Complex.im *ᵥ v))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im]
  rw [complex_lem_367]
  ring

private def auxDef_7519 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private theorem complex_eq_lem_256 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    aux_sym_7467 c n = fun j => ((auxDef_7519 c n j : ℝ) : ℂ) := by
  funext j
  simp [aux_sym_7467, auxDef_7519]

private theorem complex_norm_of_matrix_lem_5 (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    ‖mvpolyMatrixComplexDef_17 M P τ c n‖ = ‖eval (aux_sym_7467 c n) P‖ *
      Real.exp (-(Real.pi * (auxDef_7519 c n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_7519 c n))) := by
  rw [mvpolyMatrixComplexDef_17, norm_mul, Complex.exp_add, norm_mul, ← complex_norm_of_matrix_lem τ (auxDef_7519 c n),
    ← complex_eq_lem_256]
  have h : ‖exp (2 * Real.pi * I * (aux_sym_7467 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))‖ = 1 := by
    rw [Complex.norm_exp, complex_eq_lem_256]
    simp [dotProduct, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.div_re,
      Complex.div_im]
  rw [h, mul_one]

private def expDef_37 (t : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| + 1) ^ 2 * Real.exp (-Real.pi * (t * (m : ℝ) ^ 2 - 2 * t * |(m : ℝ)|))

private theorem aux_le_lem_904 (t : ℝ) (m : ℤ) : 0 ≤ expDef_37 t m := by
  unfold expDef_37
  positivity

private theorem aux_lem_21456 {t : ℝ} (ht : 0 < t) : Summable (expDef_37 t) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound t ht 0
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound t ht 1
  have h2 := summable_pow_mul_jacobiTheta₂_term_bound t ht 2
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun m => ?_
  simp only [expDef_37, Int.cast_abs]
  ring

private theorem prod_lem_56 {β : ℤ → ℝ} (h0 : ∀ m, 0 ≤ β m) (hβ : Summable β) :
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

private theorem complex_sum_le_of_matrix_lem_12 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : matrixComplexSumDef_13 c₀ τ) (x : Fin g → ℝ) :
    c₀ ^ 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  refine le_trans ?_ (hτ.2.2.1 x)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc₀.le
  exact mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)

private theorem prod_le_lem_52 {f : Fin g → ℝ} (hf : ∀ i, 1 ≤ f i) (j : Fin g) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  refine le_mul_of_one_le_right (by linarith [hf j]) ?_
  calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i

private def mvpolyComplexNormDef_5 {M : ℕ} (c : aux_sym_10374 g M) (P : MvPolynomial (Fin g) ℂ) : Prop :=
  ∀ n : Fin g → ℤ, ‖eval (aux_sym_7467 c n) P‖ ≤ ∏ i, (|(n i : ℝ)| + 1) ^ 2

private theorem aux_le_lem_1783 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) (i : Fin g) :
    |auxDef_7519 c n i| ≤ |(n i : ℝ)| + 1 ∧
      (n i : ℝ) ^ 2 - 2 * |(n i : ℝ)| ≤ auxDef_7519 c n i ^ 2 := by
  have ha0 : 0 ≤ ((c.1 i : ℕ) : ℝ) / M := by positivity
  have aux_sym_4153 : ((c.1 i : ℕ) : ℝ) / M ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (c.1 i).isLt.le) (Nat.cast_nonneg M)
  set a := ((c.1 i : ℕ) : ℝ) / M
  have hr : auxDef_7519 c n i = (n i : ℝ) + a := rfl
  rw [hr]
  refine ⟨(abs_add_le _ _).trans (by rw [abs_of_nonneg ha0]; linarith), ?_⟩
  have h1 := neg_abs_le (n i : ℝ)
  have h2 : -|(n i : ℝ)| * a ≤ (n i : ℝ) * a := mul_le_mul_of_nonneg_right h1 ha0
  have h3 : |(n i : ℝ)| * a ≤ |(n i : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) aux_sym_4153
  nlinarith [sq_nonneg a]

private theorem aux_lem_27975 {M : ℕ} (c : aux_sym_10374 g M) : mvpolyComplexNormDef_5 c 1 := by
  intro n
  rw [map_one, norm_one]
  calc (1 : ℝ) = ∏ _i : Fin g, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
      nlinarith [abs_nonneg (n i : ℝ)]

private theorem aux_lem_4971 {M : ℕ} (c : aux_sym_10374 g M) (j k : Fin g) :
    mvpolyComplexNormDef_5 c (X j * X k) := by
  intro n
  have hf : ∀ i, 1 ≤ |(n i : ℝ)| + 1 := fun i => by linarith [abs_nonneg (n i : ℝ)]
  rw [map_mul, eval_X, eval_X, norm_mul, complex_eq_lem_256, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.prod_pow, sq]
  exact mul_le_mul ((aux_le_lem_1783 c n j).1.trans (prod_le_lem_52 hf j))
    ((aux_le_lem_1783 c n k).1.trans (prod_le_lem_52 hf k)) (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => by linarith [hf i])

private theorem norm_le_lem_200 {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : matrixComplexSumDef_13 c₀ τ) {c : aux_sym_10374 g M} {P : MvPolynomial (Fin g) ℂ}
    (hP : mvpolyComplexNormDef_5 c P) (n : Fin g → ℤ) :
    ‖mvpolyMatrixComplexDef_17 M P τ c n‖ ≤ ∏ i, expDef_37 (c₀ ^ 2) (n i) := by
  rw [complex_norm_of_matrix_lem_5]
  simp only [expDef_37]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul (hP n) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => by positivity)
  have h1 := complex_sum_le_of_matrix_lem_12 hc₀ hτ (auxDef_7519 c n)
  have h2 : ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) ≤ ∑ i, auxDef_7519 c n i ^ 2 :=
    Finset.sum_le_sum fun i _ => (aux_le_lem_1783 c n i).2
  have h3 : ∑ i, -Real.pi * (c₀ ^ 2 * (n i : ℝ) ^ 2 - 2 * c₀ ^ 2 * |(n i : ℝ)|) =
      -Real.pi * c₀ ^ 2 * ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  have hπ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀)]

private theorem norm_sum_le_of_mvpoly_lem_2 {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : matrixComplexSumDef_13 c₀ τ) {c : aux_sym_10374 g M}
    {P : MvPolynomial (Fin g) ℂ} (hP : mvpolyComplexNormDef_5 c P) :
    Summable (mvpolyMatrixComplexDef_17 M P τ c) ∧
      ‖mvpolyMatrixComplexDef_55 M P τ c‖ ≤ (∑' m, expDef_37 (c₀ ^ 2) m) ^ g := by
  obtain ⟨hs, hle⟩ := prod_lem_56 (g := g) (aux_le_lem_904 (c₀ ^ 2))
    (aux_lem_21456 (by positivity))
  have hn : Summable fun n => ‖mvpolyMatrixComplexDef_17 M P τ c n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_lem_200 hc₀ hτ hP) hs
  refine ⟨hn.of_norm, ?_⟩
  calc ‖mvpolyMatrixComplexDef_55 M P τ c‖ ≤ ∑' n, ‖mvpolyMatrixComplexDef_17 M P τ c n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : Fin g → ℤ, ∏ i, expDef_37 (c₀ ^ 2) (n i) :=
      hn.tsum_le_tsum (norm_le_lem_200 hc₀ hτ hP) hs
    _ ≤ _ := hle

private theorem det_norm_le_of_matrix_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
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

private theorem mem_of_matrix_complex_lem_12 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    τ ∈ matrixComplexDef_18 g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem matrix_complex_le_lem_24 (h_step_51523 : matrixComplexDef_187) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (M : ℕ) : ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      matrixComplexSumDef_13 c₀ τ → ∀ f : Frame g M, ‖auxDef_8630 M τ f‖ ≤ K := by
  refine ⟨(Fintype.card (Option (auxDef_8359 g))).factorial *
    ((∑' m, expDef_37 (c₀ ^ 2) m) ^ g) ^ Fintype.card (Option (auxDef_8359 g)),
    fun τ hτ h_step_23599 f => det_norm_le_of_matrix_lem_2 _ fun s t => ?_⟩
  cases t with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    rw [(h_step_51523 g M τ (f s)).1]
    exact (norm_sum_le_of_mvpoly_lem_2 hc₀ h_step_23599 (aux_lem_27975 _)).2
  | some p =>
    simp only [Matrix.of_apply, Option.elim_some]
    rw [(h_step_51523 g M τ (f s)).2 (mem_of_matrix_complex_lem_12 hτ) p]
    exact (norm_sum_le_of_mvpoly_lem_2 hc₀ h_step_23599 (aux_lem_4971 _ _ _)).2

private theorem complex_exp_lem_32 {M : ℕ} (hM : M ≠ 0) (l : ℤ) :
    ∑ b : Fin M, exp (2 * Real.pi * I * ((l : ℂ) * (((b : ℕ) : ℂ) / M))) =
      if (M : ℤ) ∣ l then (M : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  set ζ := exp (2 * Real.pi * I / M) with h_step_2941
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℂ) / M))) = (ζ ^ l) ^ b := fun b => by
    rw [h_step_2941, ← exp_int_mul, ← exp_nat_mul]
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

private theorem complex_exp_lem_13 {M : ℕ} (hM : M ≠ 0) (l : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (l j : ℂ) * (((b j : ℕ) : ℂ) / M)) =
      if ∀ j, (M : ℤ) ∣ l j then (M : ℂ) ^ g else 0 := by
  simp only [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_sum fun j (b : Fin M) =>
    exp (2 * Real.pi * I * ((l j : ℂ) * (((b : ℕ) : ℂ) / M)))]
  simp only [complex_exp_lem_32 hM]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem complex_exp_of_matrix_lem_30 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hsum : ∀ c : aux_sym_10374 g M, Summable (mvpolyMatrixComplexDef_17 M 1 τ c)) :
    ∑ b : Fin g → Fin M, mvpolyMatrixComplexDef_55 M 1 τ ((fun _ => ⟨0, hM⟩), b) =
      (M : ℂ) ^ g * ∑' k : Fin g → ℤ, exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
  set T : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ))) with hT
  set F : (Fin g → ℤ) → ℂ := fun n =>
    if ∀ j, (M : ℤ) ∣ n j then (M : ℂ) ^ g * T n else 0 with hF
  have hi : Function.Injective fun (k : Fin g → ℤ) j => (M : ℤ) * k j := fun k k' h =>
    funext fun j => mul_left_cancel₀ (by exact_mod_cast hM.ne') (congrFun h j)
  have h1 : ∀ n, ∑ b : Fin g → Fin M, mvpolyMatrixComplexDef_17 M 1 τ ((fun _ => ⟨0, hM⟩), b) n = F n := by
    intro n
    have e : ∀ b : Fin g → Fin M, mvpolyMatrixComplexDef_17 M 1 τ ((fun _ => ⟨0, hM⟩), b) n =
        T n * exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M)) := by
      intro b
      have hs : aux_sym_7467 ((fun _ => ⟨0, hM⟩), b) n = fun j => (n j : ℂ) := by
        funext j
        simp [aux_sym_7467]
      simp only [mvpolyMatrixComplexDef_17, hs, map_one, one_mul, hT, ← Complex.exp_add]
      simp [dotProduct]
    simp only [e, ← Finset.mul_sum, complex_exp_lem_13 hM.ne' n, hF]
    split_ifs <;> ring
  have h2 : Function.support F ⊆ Set.range fun (k : Fin g → ℤ) j => (M : ℤ) * k j := by
    intro n hn
    have h : ∀ j, (M : ℤ) ∣ n j := by
      by_contra h
      exact hn (by simp [hF, h])
    choose k hk using h
    exact ⟨k, funext fun j => (hk j).symm⟩
  calc ∑ b : Fin g → Fin M, mvpolyMatrixComplexDef_55 M 1 τ ((fun _ => ⟨0, hM⟩), b)
      = ∑' n, ∑ b : Fin g → Fin M, mvpolyMatrixComplexDef_17 M 1 τ ((fun _ => ⟨0, hM⟩), b) n := by
        simp only [mvpolyMatrixComplexDef_55]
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

private theorem complex_of_matrix_lem_36 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (h_step_23599 : matrixComplexSumDef_13 c₀ τ) :
    AuxNs1845 c₀ (1 / c₀) (τ.map Complex.im) := by
  refine ⟨?_, fun i j => ?_, h_step_23599.2.2.1, h_step_23599.1⟩
  · ext i j
    simp [hτ.1.apply i j]
  · have h := h_step_23599.2.1 i j
    simp only [Matrix.map_apply]
    rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact h

private theorem matrix_complex_le_lem_4 (h_step_51523 : matrixComplexDef_187) (h_step_49945 : mvpolyMatrixComplexDef_8) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ M₁ : ℕ, ∀ M : ℕ, 0 < M → M₁ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      AuxNs1421 τ → matrixComplexSumDef_13 c₀ τ → ∃ c : aux_sym_10374 g M, 1 / 2 ≤ ‖matrixComplexDef_138 M τ c‖ := by
  obtain ⟨N₀, K, κ, hκ, hD⟩ := h_step_49945 g 0 c₀ (1 / c₀) 0 hc₀
  have hlim : Tendsto (fun M : ℕ => K * Real.exp (-κ * M)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    simpa using h.const_mul K
  have aux_sym_398 := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (aux_sym_398.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀))
  refine ⟨M₁, fun M hM h_step_22720 τ hτ h_step_23599 => ?_⟩
  obtain ⟨h_step_41736, hN⟩ := hM₁ M h_step_22720
  set Y := τ.map Complex.im
  obtain ⟨hs, hb⟩ := hD M hN Y (complex_of_matrix_lem_36 hc₀ hτ h_step_23599) 0 (by simp) 1 (by simp)
  set D : (Fin g → ℤ) → ℝ := fun k =>
    ‖MvPolynomial.eval (fun i => (auxDef_5455 0 M k i : ℂ)) (1 : MvPolynomial (Fin g) ℂ)‖ *
      Real.exp (-Real.pi * (auxDef_5455 0 M k ⬝ᵥ Y *ᵥ auxDef_5455 0 M k)) with h_step_7547
  set S : (Fin g → ℤ) → ℂ := fun k =>
    exp (Real.pi * I * ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) with hS
  have hnorm : ∀ k, ‖S k‖ = D k := by
    intro k
    have e : (fun j => (M : ℂ) * k j) = fun j => ((auxDef_5455 0 M k j : ℝ) : ℂ) := by
      funext j
      simp [auxDef_5455]
    simp only [hS, h_step_7547, e, complex_norm_of_matrix_lem, map_one, norm_one, one_mul, neg_mul]
    rfl
  have h_step_54115 : Summable S := Summable.of_norm (hs.congr fun k => (hnorm k).symm)
  have h_step_51808 : ∀ k : Fin g → ℤ, ‖(if k = 0 then 0 else S k)‖ = if k = 0 then 0 else D k := by
    intro k
    split_ifs <;> simp [hnorm]
  have h_step_30864 : ∀ k, 0 ≤ D k := fun k => by rw [← hnorm]; exact norm_nonneg _
  have h_step_54894 : Summable fun k : Fin g → ℤ => ‖(if k = 0 then 0 else S k)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [h_step_51808]
    split_ifs
    · exact h_step_30864 k
    · exact le_rfl
  have hcoeff : ∑ m ∈ (1 : MvPolynomial (Fin g) ℂ).support, ‖(1 : MvPolynomial (Fin g) ℂ).coeff m‖
      = 1 := by
    rw [MvPolynomial.support_one]
    simp
  have hE : ‖∑' k : Fin g → ℤ, (if k = 0 then 0 else S k)‖ ≤ K * Real.exp (-κ * M) := by
    refine (norm_tsum_le_tsum_norm h_step_54894).trans ?_
    simp only [h_step_51808]
    refine hb.trans (le_of_eq ?_)
    rw [hcoeff]
    simp
  have hS0 : S 0 = 1 := by simp [hS]
  have hsum : ‖∑' k, S k‖ ≥ 1 / 2 := by
    rw [h_step_54115.tsum_eq_add_tsum_ite 0, hS0]
    have := norm_sub_norm_le (1 : ℂ) (-∑' k : Fin g → ℤ, (if k = 0 then 0 else S k))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h_step_12338 : ∀ c : aux_sym_10374 g M, Summable (mvpolyMatrixComplexDef_17 M 1 τ c) := fun c =>
    (norm_sum_le_of_mvpoly_lem_2 hc₀ h_step_23599 (aux_lem_27975 c)).1
  have hav := complex_exp_of_matrix_lem_30 hM h_step_12338
  have : Nonempty (Fin g → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ‖∑ b : Fin g → Fin M, mvpolyMatrixComplexDef_55 M 1 τ ((fun _ => ⟨0, hM⟩), b)‖ <
      (M : ℝ) ^ g * (1 / 2) := by
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ b : Fin g → Fin M, ‖mvpolyMatrixComplexDef_55 M 1 τ ((fun _ => ⟨0, hM⟩), b)‖
        < ∑ _b : Fin g → Fin M, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => by
            rw [← (h_step_51523 g M τ _).1]
            exact hcon _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  rw [hav, norm_mul, norm_pow, Complex.norm_natCast] at hlt
  have hMg : 0 < (M : ℝ) ^ g := by positivity
  nlinarith

theorem aux_lem_13072 : auxDef_2710 := by
  intro h_step_6228 hSA hSR h_step_49945 h_step_51523 g
  obtain ⟨c₀, hc₀, h_step_23599⟩ := hSR g
  obtain ⟨M₁, hM₁⟩ := matrix_complex_le_lem_4 (g := g) h_step_51523 h_step_49945 hc₀
  refine ⟨2 * (M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h2 : 2 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_step_22720 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨K₃, hK₃⟩ := matrix_complex_le_lem_24 (g := g) h_step_51523 hc₀ M
  refine ⟨max K₃ 0 * 2 ^ auxDef_4242 g, fun τ hτ f' => ?_⟩
  obtain ⟨γ, hγ, h_step_52539⟩ := h_step_23599 τ hτ
  obtain ⟨hunit, h_step_15608, -⟩ := hSA g γ hγ τ hτ
  obtain ⟨σ, ζ, hζ, H⟩ := h_step_6228 g M h2 hM γ hγ
  obtain ⟨h, hh, hθ, hW⟩ := H τ hτ
  obtain ⟨c, hc⟩ := hM₁ M hM h_step_22720 _ h_step_15608 h_step_52539
  refine ⟨σ c, ?_⟩
  have aux_sym_8602 : h ≠ 0 := by
    rintro rfl
    exact hunit.ne_zero (by rw [← hh]; simp)
  have h_step_40416 := hW fun s => σ.symm (f' s)
  simp only [Equiv.apply_symm_apply] at h_step_40416
  have aux_sym_8200 : ‖∏ s, ζ (σ.symm (f' s))‖ = 1 := by
    rw [norm_prod]
    simp [hζ]
  have h_step_48380 : ‖auxDef_8630 M (matrixComplexDef_22 γ τ) fun s => σ.symm (f' s)‖ =
      ‖h‖ ^ auxDef_4242 g * ‖auxDef_8630 M τ f'‖ := by
    rw [h_step_40416, norm_mul, norm_mul, norm_pow, aux_sym_8200, mul_one]
  have h_step_23168 : ‖matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c‖ = ‖h‖ * ‖matrixComplexDef_138 M τ (σ c)‖ := by
    rw [hθ c, norm_mul, norm_mul, hζ, mul_one]
  have hbound := hK₃ _ h_step_15608 h_step_52539 fun s => σ.symm (f' s)
  have hpos : 0 < ‖h‖ ^ auxDef_4242 g := pow_pos (norm_pos_iff.2 aux_sym_8602) _
  have aux_sym_3753 : 1 ≤ 2 ^ auxDef_4242 g *
      ‖matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c‖ ^ auxDef_4242 g := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have key : ‖h‖ ^ auxDef_4242 g * ‖auxDef_8630 M τ f'‖ ≤
      ‖h‖ ^ auxDef_4242 g * (max K₃ 0 * 2 ^ auxDef_4242 g *
        ‖matrixComplexDef_138 M τ (σ c)‖ ^ auxDef_4242 g) := by
    rw [← h_step_48380]
    calc _ ≤ max K₃ 0 := hbound.trans (le_max_left _ _)
      _ = max K₃ 0 * 1 := (mul_one _).symm
      _ ≤ max K₃ 0 * (2 ^ auxDef_4242 g *
          ‖matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c‖ ^ auxDef_4242 g) :=
        mul_le_mul_of_nonneg_left aux_sym_3753 (le_max_right _ _)
      _ = _ := by
        rw [h_step_23168, mul_pow]
        ring
  exact le_of_mul_le_mul_left key hpos

end aux_sym_5167.aux_sym_6953
