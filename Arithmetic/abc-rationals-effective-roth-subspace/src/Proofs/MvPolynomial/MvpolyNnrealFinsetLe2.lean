import Proofs.MvPolynomial.MvpolyLogNnreal2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 MvPolynomial

private theorem aux_le_lem_3195 (a b : ℤ) : aux_sym_5167.aux_sym_17 (a * b) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b := by
  unfold aux_sym_5167.aux_sym_17
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem sum_prod_le_of_finset_lem_13 {α : Type} (t : Finset α) (x : α → ℤ) :
    aux_sym_5167.aux_sym_17 (∏ i ∈ t, x i) ≤ ∑ i ∈ t, aux_sym_5167.aux_sym_17 (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_5167.aux_sym_17]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (aux_le_lem_3195 _ _).trans (by linarith)

private theorem le_of_mvpoly_lem_40 {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    aux_sym_10427 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem aux_eq_lem_1338 {n k : ℕ} :
    (auxDef_4315 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [auxDef_4315]

private theorem aux_le_lem_5846 {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    aux_sym_5226 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [aux_sym_5226, Nat.ceil_le, aux_eq_lem_1338]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem aux_le_lem_4246 {k : ℕ} (hk : 1 ≤ k) :
    0 < auxDef_11171 k ∧ auxDef_11171 k ≤ 1 / 40 := by
  have aux_sym_10106 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold auxDef_11171; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem aux_le_lem_10017 {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (auxDef_4315 n k : ℝ) ∧ 1 / (auxDef_4315 n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [aux_eq_lem_1338]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem aux_le_lem_8571 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ auxDef_7826 n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_7826 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have aux_sym_2065 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * auxDef_7826 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold auxDef_7826 auxDef_11171 auxDef_4985
    rw [aux_eq_lem_1338]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold auxDef_7826
    have := (aux_le_lem_4246 hk).1
    have := (aux_le_lem_10017 (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem card_le_lem_387 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (auxDef_6520 ι φ s) ≤ auxDef_12524 k ∧
      Fintype.card (auxDef_12439 κ φ s) ≤ auxDef_12524 k ∧
      Fintype.card φ ≤ auxDef_12524 k ∧ n ≤ auxDef_12524 k ∧ s ≤ auxDef_12524 k ∧ k < auxDef_12524 k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have h_step_45654 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h_step_54237 : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [auxDef_12524, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem eval_sum_ne_zero_of_mvpoly_lem (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {aux_sym_10966 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (aux_sym_5952 : 0 < J) (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (hM : M
        ≠ 0)
    (h_step_19980 : aux_sym_5167.aux_sym_17 M ≤ k * J) :
    (∀ l, 0 ≤ mvpolyDef_167 (s := s) n k τ u l ∧ mvpolyDef_167 (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ auxDef_12524 k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ mvpolyEvalProdDef_2 s z u M ∧ aux_sym_5167.aux_sym_17 (eval z (u j f)) ≤ (auxDef_4985 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ auxDef_2740 k γ j ∧
      auxDef_2740 k γ j + 1 / (auxDef_12524 k : ℝ) ≤
        ∑ f, g j f * (aux_sym_5167.aux_sym_17 (eval z (u j f)) / (auxDef_4985 k * J))) ∧
    mvpolyEvalProdDef_2 s z u M ≠ 0 ∧
      aux_sym_5167.aux_sym_17 (mvpolyEvalProdDef_2 s z u M) ≤ (auxDef_12524 k : ℝ) * (auxDef_4985 k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have aux_sym_9897 : (auxDef_4985 k : ℝ) = 4 * k := by simp [auxDef_4985]
  have h_step_6777 : (auxDef_12524 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [auxDef_12524]
  obtain ⟨aux_sym_4786, hT⟩ := aux_le_lem_8571 hk hnk
  obtain ⟨he0, he1⟩ := aux_le_lem_4246 hk
  obtain ⟨hr0, hr1⟩ := aux_le_lem_10017 (n := n) hk
  have h_step_31637 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h_step_43166 : ∀ l, (aux_sym_5226 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast aux_le_lem_5846 (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (aux_sym_5226 n k τ l : ℝ) * auxDef_7826 n k ∧
        (aux_sym_5226 n k τ l : ℝ) * auxDef_7826 n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (h_step_43166 l) aux_sym_4786]⟩
    · change 0 ≤ auxDef_7826 n k ∧ auxDef_7826 n k ≤ 1 / 4
      exact ⟨aux_sym_4786, by nlinarith [mul_le_mul_of_nonneg_right hN1 aux_sym_4786]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (auxDef_4985 k : ℝ)) ∧ 1 / (4 * (auxDef_4985 k : ℝ)) ≤ 1 / 4
        rw [aux_sym_9897]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (aux_sym_10427 (aux_sym_5226 n k τ) (u j f) : ℝ) * auxDef_7826 n k ∧
          (aux_sym_10427 (aux_sym_5226 n k τ) (u j f) : ℝ) * auxDef_7826 n k ≤ 1 / 4
        have hE : (aux_sym_10427 (aux_sym_5226 n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (le_of_mvpoly_lem_40 (u j f) fun l => aux_le_lem_5846 (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE aux_sym_4786, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + auxDef_11171 k) / (auxDef_4985 k : ℝ) ∧
          (1 / 4 + auxDef_11171 k) / (auxDef_4985 k : ℝ) ≤ 1 / 4
        rw [aux_sym_9897, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (auxDef_4315 n k : ℝ) + 2 * auxDef_11171 k) / (auxDef_4985 k : ℝ) ∧
          (1 / (auxDef_4315 n k : ℝ) + 2 * auxDef_11171 k) / (auxDef_4985 k : ℝ) ≤ 1 / 4
        rw [aux_sym_9897, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, h_step_38512, h_step_29846, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, h_step_38512, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold auxDef_12524
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [aux_sym_9897]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK aux_sym_5952.le]
    · exact div_nonneg (add_nonneg h_step_29846 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (aux_sym_5167.aux_sym_17 (eval z (u j f)) / (auxDef_4985 k * J)) =
          (∑ f, (g j f : ℝ) * (aux_sym_5167.aux_sym_17 (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [aux_sym_9897]
        ring
      have h_step_41736 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, auxDef_2740, aux_sym_9897, h_step_6777]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have aux_sym_8200 : aux_sym_5167.aux_sym_17 (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc aux_sym_5167.aux_sym_17 (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, aux_sym_5167.aux_sym_17 (eval z (u j
          f)) :=
            (sum_prod_le_of_finset_lem_13 _ _).trans (Finset.sum_le_sum fun j _ => sum_prod_le_of_finset_lem_13 _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have h_step_54237 : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have h_step_55443 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [mvpolyEvalProdDef_2, h_step_6777, aux_sym_9897]
    nlinarith [aux_le_lem_3195 M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right h_step_55443 aux_sym_5952.le,
      mul_le_mul_of_nonneg_right h_step_54237 (by linarith : (0 : ℝ) ≤ J / 4)]

end aux_sym_4781.AuxNs1107
