module
public import Proofs.Weierstrass.WeierstrassDetPrime

@[expose] public section

namespace AuxNs3019

private lemma mvpoly_eval_lem_12 (A B : ℤ) (w : Fin 2 → ℤ) (p : Fin 2 → MvPolynomial (Fin 2) ℤ) :
    (fun k ↦ MvPolynomial.eval w (aux_sym_689 A B p k)) =
      aux_sym_689 A B (fun k ↦ MvPolynomial.eval w (p k)) := by
  funext k
  fin_cases k <;> simp [aux_sym_689]

private lemma mvpoly_eval_eq_lem_41 (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) :
    (fun k ↦ MvPolynomial.eval w (aux_sym_7298 A B i k)) = (aux_sym_689 A B)^[i] w := by
  induction i with
  | zero =>
    funext k
    fin_cases k <;> simp [aux_sym_7298]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact mvpoly_eval_lem_12 A B w (aux_sym_7298 A B i)

private lemma mvpoly_eval_eq_lem_24 (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    MvPolynomial.eval w (aux_sym_7298 A B i k) = (aux_sym_689 A B)^[i] w k :=
  congrFun (mvpoly_eval_eq_lem_41 A B w i) k

private lemma aux_eq_lem_12588 (A B : ℤ) (v : Fin 2 → ℤ) :
    (fun k ↦ ((aux_sym_689 A B v k : ℤ) : ℝ)) = aux_sym_689 A B (fun k ↦ (v k : ℝ)) := by
  funext k
  fin_cases k <;> simp [aux_sym_689]

private lemma aux_lem_27671 (A B : ℤ) (v : Fin 2 → ℤ) (i : ℕ) :
    (fun k ↦ (((aux_sym_689 A B)^[i] v k : ℤ) : ℝ)) = (aux_sym_689 A B)^[i] (fun k ↦ (v k : ℝ)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact aux_eq_lem_12588 A B _

private lemma aux_eq_lem_11862 (A B : ℤ) (v : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    (((aux_sym_689 A B)^[i] v k : ℤ) : ℝ) = (aux_sym_689 A B)^[i] (fun k ↦ (v k : ℝ)) k :=
  congrFun (aux_lem_27671 A B v i) k

private lemma aux_eq_lem_9543 (A B g a b : ℤ) :
    aux_sym_689 A B ![a * g, b * g] = g ^ 4 • aux_sym_689 A B ![a, b] := by
  funext k
  fin_cases k <;> simp [aux_sym_689] <;> ring

private lemma aux_ne_zero_lem_958 (hC : auxDef_9383) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    {w : Fin 2 → ℤ} (hw : w ≠ 0) : aux_sym_689 A B w ≠ 0 := by
  have hg : 0 < Int.gcd (w 0) (w 1) := by
    rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
    rintro ⟨h0, h1⟩
    apply hw
    funext k
    fin_cases k <;> simp [h0, h1]
  obtain ⟨g, a, b, hg0, hab, ha, hb⟩ := Int.exists_gcd_one' hg
  have hwe : w = ![a * g, b * g] := by
    funext k
    fin_cases k <;> simp [ha, hb]
  intro h0
  rw [hwe, aux_eq_lem_9543] at h0
  have h_step_28395 : ((g : ℤ)) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg0.ne')
  have h1 : aux_sym_689 A B ![a, b] = 0 := by
    funext k
    have h := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left h_step_28395
  have aux_sym_2075 := hC A B hD a b (Int.isCoprime_iff_gcd_eq_one.mpr hab)
  rw [h1] at aux_sym_2075
  have h4 : (4 : ℤ) * aux_sym_2112 A B = 0 := by simpa using aux_sym_2075
  exact hD (by linarith)

private lemma aux_ne_zero_lem_607 (hC : auxDef_9383) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    {w : Fin 2 → ℤ} (hw : w ≠ 0) (i : ℕ) : (aux_sym_689 A B)^[i] w ≠ 0 := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact aux_ne_zero_lem_958 hC hD ih

private lemma norm_eq_lem_114 (w : Fin 2 → ℤ) : ‖(fun k ↦ (w k : ℝ))‖ = ‖w‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    rw [Int.norm_cast_real]
    exact norm_le_pi_norm w k
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    simpa [Int.norm_eq_abs] using norm_le_pi_norm (fun k ↦ (w k : ℝ)) k

private lemma norm_le_lem_13 {w : Fin 2 → ℤ} (hw : w ≠ 0) : 1 ≤ ‖(fun k ↦ (w k : ℝ))‖ := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h
    exact hw (funext fun k ↦ not_not.mp fun hk ↦ h ⟨k, hk⟩)
  have h1 : (1 : ℝ) ≤ |(w k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  calc (1 : ℝ) ≤ |(w k : ℝ)| := h1
    _ ≤ _ := by simpa using norm_le_pi_norm (fun k ↦ (w k : ℝ)) k

private lemma aux_le_lem_7044 {L : ℕ → ℝ} {c : ℝ} (h : ∀ i, 4 * L i ≤ L (i + 1) + c) :
    ∀ d i, 4 ^ d * L i ≤ L (i + d) + c * (4 ^ d - 1) / 3
  | 0, i => by simp
  | d + 1, i => by
    have h1 := aux_le_lem_7044 h d (i + 1)
    have h2 := h i
    rw [show i + 1 + d = i + (d + 1) by ring] at h1
    have h4 : (0 : ℝ) ≤ 4 ^ d := by positivity
    calc (4 : ℝ) ^ (d + 1) * L i = 4 ^ d * (4 * L i) := by ring
      _ ≤ 4 ^ d * (L (i + 1) + c) := mul_le_mul_of_nonneg_left h2 h4
      _ = 4 ^ d * L (i + 1) + 4 ^ d * c := by ring
      _ ≤ L (i + (d + 1)) + c * (4 ^ d - 1) / 3 + 4 ^ d * c := by linarith
      _ = L (i + (d + 1)) + c * (4 ^ (d + 1) - 1) / 3 := by ring

private lemma aux_sym_2108 {L : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, 4 * L i ≤ L (i + 1) + c)
    {i m : ℕ} (aux_sym_6739 : i ≤ m) : 3 * L i ≤ 3 * 4 ^ i / 4 ^ m * L m + c := by
  have key := aux_le_lem_7044 h (m - i) i
  rw [Nat.add_sub_of_le aux_sym_6739] at key
  have hm : (4 : ℝ) ^ m = 4 ^ i * 4 ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le aux_sym_6739]
  have aux_sym_8999 : (0 : ℝ) < 4 ^ i := by positivity
  have aux_sym_2439 : (0 : ℝ) < 4 ^ (m - i) := by positivity
  set q : ℝ := 4 ^ (m - i)
  have e : 3 * 4 ^ i / 4 ^ m * L m = 3 * L m / q := by
    rw [hm]
    field_simp
  have h2 : 3 * L i * q ≤ 3 * L m + c * q := by nlinarith
  rw [e, div_add' _ _ _ aux_sym_2439.ne', le_div_iff₀ aux_sym_2439]
  exact h2

private lemma sum_eq_lem_570 (j : ℕ) : ∑ i : Fin j, (3 : ℝ) * 4 ^ (i : ℕ) = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private lemma sum_le_lem_74 {L : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, 4 * L i ≤ L (i + 1) + c) {j m : ℕ} (hjm : j ≤ m) :
    ∑ i : Fin j, 3 * L i ≤ ((4 : ℝ) ^ j - 1) / 4 ^ m * L m + j * c := by
  calc ∑ i : Fin j, 3 * L i ≤ ∑ i : Fin j, (3 * 4 ^ (i : ℕ) / 4 ^ m * L m + c) :=
        Finset.sum_le_sum fun i _ ↦ aux_sym_2108 hc h (by have := i.isLt; omega)
    _ = ((4 : ℝ) ^ j - 1) / 4 ^ m * L m + j * c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, sum_eq_lem_570]
        simp

private lemma aux_le_lem_10558 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ)
    (a b : Fin j → Fin 4) :
    |((aux_sym_1471 A B j v a b : ℤ) : ℝ)| ≤
      ∏ i : Fin j, ‖(aux_sym_689 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ))‖ ^ 3 := by
  have h_step_1308 : ((aux_sym_1471 A B j v a b : ℤ) : ℝ) = ∏ i : Fin j,
      (aux_sym_689 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ)) 0 ^ (a i : ℕ) *
      (aux_sym_689 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ)) 1 ^ (3 - (a i : ℕ)) := by
    simp only [aux_sym_1471, Matrix.of_apply, mvpolyProdDef_2, map_prod, map_mul, map_pow,
      Int.cast_prod, Int.cast_mul, Int.cast_pow, mvpoly_eval_eq_lem_24, aux_eq_lem_11862]
  rw [h_step_1308, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  set x := (aux_sym_689 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ))
  have h0 : |x 0| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 0)
  have h1 : |x 1| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 1)
  have ha : (a i : ℕ) + (3 - (a i : ℕ)) = 3 := by have := (a i).isLt; omega
  rw [abs_mul, abs_pow, abs_pow]
  calc |x 0| ^ (a i : ℕ) * |x 1| ^ (3 - (a i : ℕ)) ≤ ‖x‖ ^ (a i : ℕ) * ‖x‖ ^ (3 - (a i : ℕ)) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 _) (pow_le_pow_left₀ (abs_nonneg _) h1 _)
          (by positivity) (by positivity)
    _ = ‖x‖ ^ 3 := by rw [← pow_add, ha]

private lemma aux_le_lem_3679 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (R : n → ℝ)
    (hM : ∀ a b, |M a b| ≤ R b) : |M.det| ≤ (Fintype.card n).factorial * ∏ b, R b := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  calc |M.det| = abv M.det := rfl
    _ = abv (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        congr_arg abv (Matrix.det_apply _)
    _ ≤ ∑ σ : Equiv.Perm n, abv (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, abv (M (σ i) i) :=
        Finset.sum_congr rfl fun σ _ ↦ by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ i, R i :=
        Finset.sum_le_sum fun σ _ ↦
          Finset.prod_le_prod₀ (fun i _ ↦ abv.nonneg _) fun i _ ↦ hM (σ i) i
    _ = (Fintype.card n).factorial * ∏ b, R b := by
        simp [Fintype.card_perm]
theorem aux_lem_19079 : auxDef_12740 := by
  intro aux_sym_9176 hC A B hD j m v hjm aux_sym_6589
  set C : ℝ := (auxDef_3730 : ℝ)
  have h_step_35525 : 0 ≤ C := Nat.cast_nonneg _
  have aux_sym_5952 : 0 ≤ logDef_64 A B := Real.log_nonneg (le_max_of_le_right (by norm_num))
  have hc : 0 ≤ C * logDef_64 A B := mul_nonneg h_step_35525 aux_sym_5952
  have aux_sym_5024 : ∀ u : Fin 2 → ℝ, u ≠ 0 →
      4 * Real.log ‖u‖ ≤ Real.log ‖aux_sym_689 A B u‖ + C * logDef_64 A B := by
    intro u hu
    have h1 := (abs_le.mp (aux_sym_9176 A B hD u hu)).1
    linarith
  obtain ⟨x, hx⟩ : ∃ x : (Fin j → Fin 4) → ℕ → Fin 2 → ℝ,
      x = fun b i ↦ (aux_sym_689 A B)^[i] (fun k ↦ (v b k : ℝ)) := ⟨_, rfl⟩
  have hxe : ∀ b i, x b i = (aux_sym_689 A B)^[i] (fun k ↦ (v b k : ℝ)) := fun b i ↦ by rw [hx]
  have hx1 : ∀ b i, 1 ≤ ‖x b i‖ := by
    intro b i
    have h := norm_le_lem_13 (aux_ne_zero_lem_607 hC hD (aux_sym_6589 b) i)
    rwa [aux_lem_27671, ← hxe] at h
  have hL : ∀ b i, 4 * Real.log ‖x b i‖ ≤
      Real.log ‖x b (i + 1)‖ + C * logDef_64 A B := by
    intro b i
    have aux_sym_8036 : x b i ≠ 0 := fun h ↦ by
      have h' := hx1 b i
      rw [h, norm_zero] at h'
      norm_num at h'
    have h := aux_sym_5024 _ aux_sym_8036
    rwa [hxe b (i + 1), Function.iterate_succ_apply', ← hxe]
  have hR1 : ∀ b, 1 ≤ ∏ i : Fin j, ‖x b i‖ ^ 3 := fun b ↦ by
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin j, ‖x b i‖ ^ 3 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ one_le_pow₀ (hx1 b i)
  have h_step_8789 : ∀ b, 0 < ∏ i : Fin j, ‖x b i‖ ^ 3 := fun b ↦ one_pos.trans_le (hR1 b)
  have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
  have aux_sym_6395 : |((aux_sym_1471 A B j v).det : ℝ)| ≤
      ((4 ^ j).factorial : ℝ) * ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3 := by
    rw [Int.cast_det, ← hcard]
    refine aux_le_lem_3679 _ (fun b ↦ ∏ i : Fin j, ‖x b i‖ ^ 3) fun a b ↦ ?_
    simp only [Matrix.map_apply, hxe]
    exact aux_le_lem_10558 A B j v a b
  have hk : (1 : ℝ) ≤ ((4 ^ j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have aux_sym_8200 : (1 : ℝ) ≤ ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3 := by
    calc (1 : ℝ) = ∏ _b : Fin j → Fin 4, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun b _ ↦ hR1 b
  have aux_sym_5417 : Real.log |((aux_sym_1471 A B j v).det : ℝ)| ≤
      Real.log (((4 ^ j).factorial : ℝ) * ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3) := by
    rcases eq_or_ne ((aux_sym_1471 A B j v).det : ℝ) 0 with h0 | h0
    · rw [h0, abs_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk aux_sym_8200)
    · exact Real.log_le_log (abs_pos.mpr h0) aux_sym_6395
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun b _ ↦ (h_step_8789 b).ne')] at aux_sym_5417
  refine aux_sym_5417.trans (add_le_add le_rfl (Finset.sum_le_sum fun b _ ↦ ?_))
  rw [Real.log_prod (fun (i : Fin j) _ ↦ pow_ne_zero _ (one_pos.trans_le (hx1 b i)).ne')]
  simp only [Real.log_pow, Nat.cast_ofNat]
  have hs : ∑ i : Fin j, 3 * Real.log ‖x b i‖ ≤
      ((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖x b m‖ + j * (C * logDef_64 A B) :=
    sum_le_lem_74 (L := fun i ↦ Real.log ‖x b i‖) hc (hL b) hjm
  have e : ‖x b m‖ = ‖(aux_sym_689 A B)^[m] (v b)‖ := by
    rw [hxe, ← aux_lem_27671, norm_eq_lem_114]
  have hj : (0 : ℝ) ≤ j * (C * logDef_64 A B) := mul_nonneg (Nat.cast_nonneg _) hc
  rw [e] at hs
  linarith

end AuxNs3019
