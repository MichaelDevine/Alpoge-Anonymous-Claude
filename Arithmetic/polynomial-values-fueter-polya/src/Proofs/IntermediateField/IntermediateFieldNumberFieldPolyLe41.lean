module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_4157 Finset
namespace AuxNs6523

section Arith

theorem aux_le_lem_1155 {g : ℕ} (hg : 1 ≤ g) :
    g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with h | h
  · obtain rfl : g = 1 := by omega
    norm_num
  · calc g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 ≤ (g + 2) ^ 4 := by ring_nf; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem log_le_lem_320 : Real.log 2 ≤ 0.6932 := by
  have := Real.log_two_lt_d9
  linarith

theorem log_le_lem_836 {g c : ℕ} (hg : 2 ≤ g) (hc : c ≤ g) {H Hc : ℝ} (hH : 0 ≤ H)
    (h_step_3871 : 0 ≤ Hc) (hX : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1)) :
    ((c : ℝ) + 1) * (((g : ℝ) + 1) * (Hc + ((c : ℝ) + 1) * H) +
      2 * ((c : ℝ) + 2) * Real.log (((c + 2) * g + 2 : ℕ))) ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by linarith)
  have aux_sym_5417 : Real.log (((c + 2) * g + 2 : ℕ)) ≤ Real.log 2 + 2 * L := by
    rw [hL, ← Real.log_rpow (by linarith), ← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    rw [show ((g : ℝ) + 1) ^ (2 : ℝ) = ((g : ℝ) + 1) ^ (2 : ℕ) by norm_cast]
    nlinarith
  have aux_sym_7560 := log_le_lem_320
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_47768 : 0 ≤ Real.log (((c + 2) * g + 2 : ℕ)) := Real.log_natCast_nonneg _
  have aux_sym_6716 : ((c : ℝ) + 1) * (((g : ℝ) + 1) * (Hc + ((c : ℝ) + 1) * H) +
      2 * ((c : ℝ) + 2) * Real.log (((c + 2) * g + 2 : ℕ))) ≤
      ((g : ℝ) + 1) * (((g : ℝ) + 1) * (2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L + ((g : ℝ) + 1) * H) +
        2 * ((g : ℝ) + 2) * (Real.log 2 + 2 * L)) := by
    gcongr
  refine aux_sym_6716.trans ?_
  rcases Nat.lt_or_ge g 3 with h3 | h3
  · obtain rfl : g = 2 := by omega
    have aux_sym_7299 : L ≤ 2 * 0.6932 := by
      rw [hL]
      calc Real.log ((2 : ℕ) + 1 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        _ ≤ 2 * 0.6932 := by linarith
    norm_num
    nlinarith
  · have h_step_48459 : L ≤ g := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by linarith)
      linarith
    rcases Nat.lt_or_ge g 4 with h4 | h4
    · obtain rfl : g = 3 := by omega
      have aux_sym_7299 : L ≤ 2 * 0.6932 := by
        rw [hL]
        calc Real.log ((3 : ℕ) + 1 : ℝ) = 2 * Real.log 2 := by
              rw [show ((3 : ℕ) + 1 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          _ ≤ 2 * 0.6932 := by linarith
      norm_num
      nlinarith
    · have h_step_28395 : (4 : ℝ) ≤ g := by exact_mod_cast h4
      have aux_sym_5406 : ((g : ℝ) + 2) ^ 6  ≤ ((g : ℝ) + 2) ^ (g + 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hA : ((g : ℝ) + 1) ^ 2 *     (2 * g ^ 3 + g + 1) ≤ ((g : ℝ) + 2) ^ 6 := by
        nlinarith [pow_pos (show (0     : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
          pow_pos (show (0 : ℝ) < g     by linarith) 3, pow_pos (show (0 : ℝ) < g by linarith) 6]
      have hB : ((g : ℝ) + 1) ^ 2 *     (2 * g ^ 2 + g + 2) * g + 2 * ((g : ℝ) + 1) * (g + 2) * (1 + 2 * g)
          ≤ ((g : ℝ) + 2) ^ 6 := by
        nlinarith [pow_pos (show (0     : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
          pow_pos (show (0 : ℝ) < g     by linarith) 3, pow_pos (show (0 : ℝ) < g by linarith) 6]
      have hC : ((g : ℝ) + 1) * (((g    : ℝ) + 1) * (2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L +
          ((g : ℝ) + 1) * H) + 2 * ((g  : ℝ) + 2) * (Real.log 2 + 2 * L)) ≤
          ((g : ℝ) + 1) ^ 2 * (2 * g    ^ 3 + g + 1) * H +
            (((g : ℝ) + 1) ^ 2 * (2     * g ^ 2 + g + 2) * g + 2 * ((g : ℝ) + 1) * (g + 2) * (1 + 2 * g)) := by
        have h1 : ((g : ℝ) + 1) ^ 2     * (2 * g ^ 2 + g + 2) * L ≤ ((g : ℝ) + 1) ^ 2 * (2 * g ^ 2 + g + 2) * g := by
          gcongr
        have h2 : 2 * ((g : ℝ) + 1)     * (g + 2) * (Real.log 2 + 2 * L) ≤ 2 * ((g : ℝ) + 1) * (g + 2) * (1 + 2 * g) := by
          gcongr
          linarith
        nlinarith
      have hpos : (0 : ℝ) ≤ ((g : ℝ)    + 2) ^ 6 := by positivity
      calc _ ≤ _ := hC
        _ ≤ ((g : ℝ) + 2) ^ 6 * H +     ((g : ℝ) + 2) ^ 6 := by nlinarith
        _ ≤ ((g : ℝ) + 2) ^ (g + 2)     * (1 + H) := by nlinarith

end Arith

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

def finrankOptionDef {ι : Type} (w : ι → F) : ℝ :=
  Height.logHeight (fun o : Option ι => o.elim 1 w) / finrank ℚ F

theorem sum_le_lem_110 {ι : Type} [Fintype ι] (w : ι → F) :
    Height.logHeight w ≤ ∑ i, Height.logHeight₁ (w i) := by
  classical
  have hx : ∀ i, (![w i, 1] : Fin 2 → F) ≠ 0 := by
    intro i h
    have := congrFun h 1
    simp at this
  have h_step_24489 : Height.logHeight (fun I : ι → Fin 2 => ∏ i, ![w i, 1] (I i)) =
      ∑ i, Height.logHeight₁ (w i) := by
    rw [Height.logHeight_fun_prod_eq (x := fun i => ![w i, 1]) hx]
    simp [Height.logHeight₁_eq_logHeight]
  rw [← h_step_24489]
  have h : w = (fun I : ι → Fin 2 => ∏ i, ![w i, 1] (I i)) ∘
      (fun j : ι => fun k : ι => if k = j then 0 else 1) := by
    funext j
    simp only [Function.comp_apply]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  conv_lhs => rw [h]
  exact Height.logHeight_comp_le _ _

theorem finrank_lt_lem_7 : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem aux_le_lem_188 {ι : Type} [Finite ι] (w : ι → F) : 0 ≤ finrankOptionDef w := by
  unfold finrankOptionDef
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem aux_le_lem_5098 {ι : Type} [Finite ι] (w : ι → F) (i : ι) :
    ht (w i) ≤ finrankOptionDef w := by
  unfold ht finrankOptionDef
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : (![w i, 1] : Fin 2 → F) =
      (fun o : Option ι => o.elim 1 w) ∘ (![some i, none] : Fin 2 → Option ι) := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem sum_le_lem_178 {ι : Type} [Fintype ι] (w : ι → F) :
    finrankOptionDef w ≤ ∑ i, ht (w i) := by
  unfold finrankOptionDef ht
  rw [← Finset.sum_div]
  gcongr
  refine (sum_le_lem_110 _).trans ?_
  rw [Fintype.sum_option]
  simp [Height.logHeight₁_one]

theorem log_card_le_of_option_lem {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Finite κ]
    (u : ι → F) (v : ι' → F) (z : κ → F) (A : κ → Option ι × Option ι' → F)
    (hA : ∀ k p, A k p = 0 ∨ A k p = 1 ∨ A k p = -1)
    (hz : ∀ k, z k = ∑ p, A k p * (p.1.elim 1 u * p.2.elim 1 v)) :
    finrankOptionDef z ≤ finrankOptionDef u + finrankOptionDef v +
      Real.log (((Fintype.card ι + 1) * (Fintype.card ι' + 1) : ℕ)) := by
  have := Fintype.ofFinite κ
  classical
  set T : Option ι × Option ι' → F := fun p => p.1.elim 1 u * p.2.elim 1 v with hT
  set A' : Option κ × (Option ι × Option ι') → F := fun q =>
    q.1.elim (if q.2 = (none, none) then 1 else 0) (fun k => A k q.2) with hA'
  have hu : (fun o : Option ι => o.elim 1 u) ≠ 0 := by
    intro h
    have := congrFun h none
    simp at this
  have aux_sym_6589 : (fun o : Option ι' => o.elim 1 v) ≠ 0 := by
    intro h
    have := congrFun h none
    simp at this
  have h_step_6216 : Height.logHeight T = Height.logHeight (fun o : Option ι => o.elim 1 u) +
      Height.logHeight (fun o : Option ι' => o.elim 1 v) :=
    Height.logHeight_fun_mul_eq hu aux_sym_6589
  have aux_sym_8385 : (fun j => ∑ p, A' (j, p) * T p) = fun o : Option κ => o.elim 1 z := by
    funext j
    cases j with
    | none =>
      simp only [hA', Option.elim_none]
      rw [Finset.sum_eq_single (none, none)]
      · simp [hT]
      · intro p _ hp
        simp [hp]
      · simp
    | some k => simp [hA', hT, hz k]
  have h_step_17840 : Height.logHeight A' ≤ 0 := by
    refine (sum_le_lem_110 A').trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases q with ⟨_ | k, p⟩
    · simp only [hA', Option.elim_none]
      split_ifs <;> simp
    · simp only [hA', Option.elim_some]
      rcases hA k p with h | h | h <;> simp [h]
  have h := Height.logHeight_linearMap_apply_le A' T
  rw [aux_sym_8385, h_step_6216] at h
  have hcard : (Nat.card (Option ι × Option ι') : ℝ) =
      (((Fintype.card ι + 1) * (Fintype.card ι' + 1) : ℕ) : ℝ) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_option]
  rw [hcard, NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_lt_lem_7 (F := F)
  unfold finrankOptionDef
  rw [← add_div, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

theorem det_le_of_matrix_lem_22 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) :
    ht M.det ≤ ∑ i, ∑ j, ht (M i j) + Fintype.card ι * Real.log ((Fintype.card ι + 1 : ℕ)) := by
  classical
  set x : ι → Option ι → F := fun i o => o.elim 1 (fun r => M r i) with hx
  set T : (ι → Option ι) → F := fun I => ∏ i, x i (I i) with hT
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i h
    have := congrFun h none
    simp [hx] at this
  have h_step_6216 : Height.logHeight T = ∑ i, Height.logHeight (x i) :=
    Height.logHeight_fun_prod_eq hx0
  set A : Fin 2 × (ι → Option ι) → F := fun q =>
    if q.1 = 0 then ∑ σ : Equiv.Perm ι,
      (if q.2 = (fun i => some (σ i)) then ((Equiv.Perm.sign σ : ℤ) : F) else 0)
    else if q.2 = (fun _ => none) then 1 else 0 with hA
  have aux_sym_8385 : (fun j => ∑ I, A (j, I) * T I) = ![M.det, 1] := by
    funext j
    fin_cases j
    · simp only [hA, Fin.zero_eta, Fin.isValue, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [hT, hx, Units.smul_def, zsmul_eq_mul]
    · simp [hA, hT, hx]
  have h_step_10671 : ∀ q, Height.logHeight₁ (A q) = 0 := by
    rintro ⟨j, I⟩
    by_cases hj : j = 0
    · simp only [hA, hj, ↓reduceIte]
      by_cases hI : ∃ σ : Equiv.Perm ι, I = fun i => some (σ i)
      · obtain ⟨σ, rfl⟩ := hI
        rw [Finset.sum_eq_single σ]
        · simp only [↓reduceIte]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        · intro τ _ hτ
          simp only [ite_eq_right_iff]
          intro h
          exact absurd (Equiv.ext fun i => (Option.some_injective _ (congrFun h i)).symm) hτ
        · simp
      · push Not at hI
        rw [Finset.sum_eq_zero]
        · simp
        · intro σ _
          simp [hI σ]
    · simp only [hA, hj, ↓reduceIte]
      split_ifs <;> simp
  have h_step_17840 : Height.logHeight A ≤ 0 := by
    refine (sum_le_lem_110 A).trans (le_of_eq ?_)
    exact Finset.sum_eq_zero fun q _ => h_step_10671 q
  have hxh : ∀ i, Height.logHeight (x i) ≤ ∑ r, Height.logHeight₁ (M r i) := by
    intro i
    refine (sum_le_lem_110 (x i)).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [hx, Height.logHeight₁_one]
  have h := Height.logHeight_linearMap_apply_le A T
  rw [aux_sym_8385, ← Height.logHeight₁_eq_logHeight, h_step_6216, NumberField.totalWeight_eq_finrank] at h
  have hcard : Real.log (Nat.card (ι → Option ι) : ℝ) =
      Fintype.card ι * Real.log ((Fintype.card ι + 1 : ℕ)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option]
    push_cast
    rw [Real.log_pow]
  rw [hcard] at h
  have hcols : ∑ i, Height.logHeight (x i) ≤ ∑ i, ∑ j, Height.logHeight₁ (M i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => hxh i
  have hd := finrank_lt_lem_7 (F := F)
  have hsum : ∑ i, ∑ j, ht (M i j) = (∑ i, ∑ j, Height.logHeight₁ (M i j)) / finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum]
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

theorem log_card_le_of_matrix_lem_9 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F)
    (a b : ι) : ht (M⁻¹ a b) ≤
      2 * (∑ i, ∑ j, ht (M i j) + Fintype.card ι * Real.log ((Fintype.card ι + 1 : ℕ))) := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Matrix.adjugate_apply]
  refine (aux_sym_8418 _ _).trans ?_
  rw [aux_lem_7544]
  have h1 := det_le_of_matrix_lem_22 M
  have h2 := det_le_of_matrix_lem_22 (M.updateRow b (Pi.single a 1))
  have h3 : ∑ i, ∑ j, ht (M.updateRow b (Pi.single a 1) i j) ≤ ∑ i, ∑ j, ht (M i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne j a with rfl | h
      · simp only [Pi.single_eq_same, aux_sym_7452]
        exact aux_sym_6339 _
      · simp only [Pi.single_eq_of_ne h, aux_sym_2091]
        exact aux_sym_6339 _
    · exact le_rfl
  linarith

def aux_decl_1023 (n : ℕ) (p : F[X]) : ℝ := finrankOptionDef (fun i : Fin (n + 1) => p.coeff i)

theorem coeff_le_of_poly_lem_36 {n : ℕ} {p : F[X]} (hp : p.natDegree ≤ n) (j : ℕ) :
    ht (p.coeff j) ≤ aux_decl_1023 n p := by
  by_cases hj : j ≤ n
  · exact aux_le_lem_5098 (fun i : Fin (n + 1) => p.coeff i) ⟨j, Nat.lt_succ_of_le hj⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (not_le.mp hj)), aux_sym_2091]
    exact aux_le_lem_188 _

theorem coeff_sum_le_of_poly_lem (n : ℕ) (p : F[X]) :
    aux_decl_1023 n p ≤ ∑ i : Fin (n + 1), ht (p.coeff i) :=
  sum_le_lem_178 _

omit [NumberField F] in
theorem coeff_sum_eq_of_poly_lem_5 {n₁ n₂ : ℕ} {p q : F[X]} (hp : p.natDegree ≤ n₁)
    (hq : q.natDegree ≤ n₂) (k : ℕ) : (p * q).coeff k = ∑ i : Fin (n₁ + 1), ∑ j : Fin (n₂ + 1),
      if (i : ℕ) + j = k then p.coeff i * q.coeff j else 0 := by
  conv_lhs => rw [p.as_sum_range' (n₁ + 1) (Nat.lt_succ_of_le hp),
    q.as_sum_range' (n₂ + 1) (Nat.lt_succ_of_le hq)]
  rw [Finset.sum_mul_sum, finsetSum_coeff]
  simp only [monomial_mul_monomial, finsetSum_coeff, coeff_monomial]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + j = k then p.coeff i * q.coeff j else 0)]

theorem log_le_of_poly_lem {n₁ n₂ : ℕ} {p q : F[X]} (hp : p.natDegree ≤ n₁)
    (hq : q.natDegree ≤ n₂) : aux_decl_1023 (n₁ + n₂) (p * q) ≤
      aux_decl_1023 n₁ p + aux_decl_1023 n₂ q + Real.log (((n₁ + 2) * (n₂ + 2) : ℕ)) := by
  have h := log_card_le_of_option_lem (fun i : Fin (n₁ + 1) => p.coeff i)
    (fun j : Fin (n₂ + 1) => q.coeff j) (fun k : Fin (n₁ + n₂ + 1) => (p * q).coeff k)
    (fun k pr => match pr with
      | (some i, some j) => if (i : ℕ) + j = k then 1 else 0
      | (none, _) => 0
      | (some _, none) => 0)
    (fun k pr => by
      rcases pr with ⟨_ | i, _ | j⟩ <;> simp only [true_or]
      split_ifs <;> simp)
    (fun k => by
      rw [coeff_sum_eq_of_poly_lem_5 hp hq, Fintype.sum_prod_type, Fintype.sum_option]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_option, Option.elim]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp)
  simp only [Fintype.card_fin] at h
  exact h

theorem log_le_of_poly_lem_4 (n : ℕ) (p q : F[X]) :
    aux_decl_1023 n (p + q) ≤ aux_decl_1023 n p + aux_decl_1023 n q + Real.log (((n + 2) * (n + 2) : ℕ)) := by
  have h := log_card_le_of_option_lem (fun i : Fin (n + 1) => p.coeff i)
    (fun j : Fin (n + 1) => q.coeff j) (fun k : Fin (n + 1) => (p + q).coeff k)
    (fun k pr => match pr with
      | (some i, none) => if i = k then 1 else 0
      | (none, some j) => if j = k then 1 else 0
      | _ => 0)
    (fun k pr => by
      rcases pr with ⟨_ | i, _ | j⟩ <;> simp only [true_or] <;> split_ifs <;> simp)
    (fun k => by
      rw [coeff_add, Fintype.sum_prod_type, Fintype.sum_option]
      simp only [Fintype.sum_option, Option.elim, mul_one, one_mul, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring)
  simp only [Fintype.card_fin] at h
  exact h

theorem log_card_le_of_poly_lem {ι : Type} (s : Finset ι) (p : ι → F[X]) (n : ℕ)
    (hp : ∀ i ∈ s, (p i).natDegree ≤ n) : aux_decl_1023 (s.card * n) (∏ i ∈ s, p i) ≤
      ∑ i ∈ s, aux_decl_1023 n (p i) + s.card * Real.log (((s.card * n + 2) * (n + 2) : ℕ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Finset.sum_empty, CharP.cast_eq_zero,
      add_zero]
    refine (coeff_sum_le_of_poly_lem 0 1).trans ?_
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hps : ∀ i ∈ s, (p i).natDegree ≤ n := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have aux_sym_8921 : (∏ i ∈ s, p i).natDegree ≤ s.card * n :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hps).trans (by simp))
    have hidx : (s.card + 1) * n = n + s.card * n := by ring
    rw [hidx]
    have hm := log_le_of_poly_lem (hp a (Finset.mem_insert_self a s)) aux_sym_8921
    have ih' := ih hps
    have aux_sym_2961 : Real.log (((s.card * n + 2) * (n + 2) : ℕ)) ≤
        Real.log ((((n + s.card * n) + 2) * (n + 2) : ℕ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.mul_le_mul_right _ (by omega)
    have aux_sym_7560 : Real.log (((n + 2) * (s.card * n + 2) : ℕ)) ≤
        Real.log ((((n + s.card * n) + 2) * (n + 2) : ℕ)) := by
      apply Real.log_le_log (by positivity)
      rw [Nat.mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ (by omega)
    have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h_step_27671 := mul_le_mul_of_nonneg_left aux_sym_2961 hc
    push_cast at aux_sym_2961 aux_sym_7560 h_step_27671 hm ih' ⊢
    linarith

theorem log_card_le_of_poly_lem_2 {ι : Type} (s : Finset ι) (p : ι → F[X]) (n : ℕ) :
    aux_decl_1023 n (∑ i ∈ s, p i) ≤
      ∑ i ∈ s, aux_decl_1023 n (p i) + s.card * Real.log (((n + 2) * (n + 2) : ℕ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, CharP.cast_eq_zero, zero_mul, add_zero]
    refine (coeff_sum_le_of_poly_lem n 0).trans ?_
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h := log_le_of_poly_lem_4 n (p a) (∑ i ∈ s, p i)
    push_cast at h ih ⊢
    linarith

end AuxNs1028

end AuxNs6523
end AuxNs3019.AuxNs6255
