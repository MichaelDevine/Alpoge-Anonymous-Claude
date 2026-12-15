module

public import Proofs.CoreArithmetic.OrderDualCoreArithmeticEqPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : TensorLiouvilleNs156}

omit [∀ v, Fintype (X v)] in
theorem CoreArithmeticNs2010.polynomial_rings_eq_zero_lem_8 {S : (∀ v, X v) → ℚ} (h : CoreArithmeticNs2010 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, IsConvexMeasureExistsPred82⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := IsConvexMeasureExistsPred82 fun v _ => x v
  simp [IsTensorLiouvillePropPred8, tensorLiouvilleDef_120, tensorPower] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem exp_prop_lem_6 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : CoreArithmeticNs2010 O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.CoreArithmeticNs3494 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      TensorLiouvilleNs44 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower k S)
        (tensorPower k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + sum_le_lem_8 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := abs_le_lem_658 T
  refine (TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 := Nat.cast_nonneg (α := ℝ) k
  by_cases matrix_linear_eq_lem_14132 : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left matrix_linear_eq_lem_14132 (by positivity : 0 ≤ L * C)]
  · refine (card_prop_lem_28 (tensorPower k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((exp_le_of_log_prime_lem hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [card_eq_lem_40, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (exp_le_of_log_prime_lem (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem CoreArithmeticNs1634.core_arithmetic_prop_lem_1092 {S T R : (∀ v, X v) → ℚ} (hA : CoreArithmeticNs1634 T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : CoreArithmeticNs2010 O S T) : CoreArithmeticNs2010 O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := exp_prop_lem_6 hT h0 h
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hTR (r + sum_le_lem_8 R) fun η hη => ?_
  have hl := abs_le_lem_658 R
  refine (((hr (η / 2) (by positivity) (2 + sum_le_lem_8 R) (by linarith)).core_arithmetic_eq_lem_264
    (O.core_arithmetic_le_lem_5686 (2 * 2 / (η / 2) ^ 2))).core_arithmetic_eq_lem_264 (O.core_arithmetic_le_lem_5686 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := TensorLiouvilleNs44.polynomial_rings_eq_lem_4 (θ := θ) (S := tensorPower n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [core_arithmetic_prop_of_sum_lem_34, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.exp_prop_lem_14 hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have core_arithmetic_le_lem_1142 := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) core_arithmetic_le_lem_1142
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := exp_le_lem_484 (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem sum_mem_lem_2108 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_prop_lem_88 {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (idealDef_180 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (matrix_linear_ne_zero_lem_350 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) :
    CoreArithmeticNs2010 O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, CoreArithmeticNs2010 O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 (sum_mem_lem_2108 _ hS) (TensorRestricts.core_arithmetic_eq_lem_114 _)
  | insert j s hj ih =>
    have hE := sum_mem_lem_2108 univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := sum_mem_lem_2108 (univ.erase j) (hP s)
    refine CoreArithmeticNs1634.core_arithmetic_prop_lem_1092 ⟨fun v a => μ v a = some j, matrix_linear_ne_zero_lem_350 j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [matrix_linear_ne_zero_lem_350 i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [idealDef_180 i x hx v]

def IsCoreArithmeticEqPred2836 {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem core_arithmetic_eq_lem_11558 (h : Integral S) : Integral (IsCoreArithmeticEqPred2836 o g S) := fun z => by
  unfold IsCoreArithmeticEqPred2836
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem core_arithmetic_ne_zero_lem_618 : CoreArithmeticNs1646 (IsCoreArithmeticEqPred2836 o g S) S :=
  CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [IsCoreArithmeticEqPred2836, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem core_arithmetic_eq_lem_14380 {z : ∀ v, Option ι × A v} (h : IsCoreArithmeticEqPred2836 o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra core_arithmetic_eq_lem_15176
  exact h (if_neg fun h' => core_arithmetic_eq_lem_15176 (h' v))

theorem sum_ne_zero_lem_74 (a : ∀ v, A v) : IsCoreArithmeticEqPred2836 o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem sum_prop_lem_112 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) : CoreArithmeticNs2010 O (∑ i, S i) (sum_eq_of_has_deriv_lem T) := by
  have hD := Integral.sum_eq_of_has_deriv_lem fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hD (core_arithmetic_eq_lem_5674 _).tensor_liouville_le_lem_2
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := sum_prop_lem_88 (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => IsCoreArithmeticEqPred2836 none (fun v a => a.1) (S i))
    (T := fun i => IsCoreArithmeticEqPred2836 (some i) (fun v a => a.2 i) (T i))
    (fun i => core_arithmetic_eq_lem_11558 (hS i))
    (fun i => ⟨core_arithmetic_eq_lem_11558 (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [sum_ne_zero_lem_74]; exact hy i⟩⟩)
    (fun i x hx v => core_arithmetic_eq_lem_14380 hx v) (fun i x hx v => core_arithmetic_eq_lem_14380 hx v) fun i =>
      CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 (core_arithmetic_eq_lem_11558 (hT i).1) core_arithmetic_ne_zero_lem_618.tensor_liouville_le_lem_2
        ((h i).tensor_liouville_eq_lem_550 (core_arithmetic_eq_lem_11558 (hT i).1)
        (TensorRestricts.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [IsCoreArithmeticEqPred2836]))
  exact CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hD
    (TensorRestricts.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, IsCoreArithmeticEqPred2836])
    (key.tensor_liouville_eq_lem_550 hD (TensorRestricts.sum_prop_lem_48 fun i => core_arithmetic_ne_zero_lem_618.tensor_liouville_le_lem_2))

theorem sum_prop_lem_74 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) :
    CoreArithmeticNs2010 O (∑ i, S i) (sum_eq_of_has_deriv_lem T) := by
  obtain ⟨q, hq, h_mem_hyp_2486⟩ := core_arithmetic_lt_lem_66 (val_iff_lem_392 (Classical.arbitrary V) S)
  have := (sum_prop_lem_112 (fun i x => by
    obtain ⟨m, hm⟩ := h_mem_hyp_2486 fun v => (x v, i)
    exact ⟨m, by simpa [val_iff_lem_392] using hm⟩) hT fun i => (h i).abs_eq_lem_10 q).abs_eq_lem_10 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem core_arithmetic_prop_lem_1092 {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : CoreArithmeticNs2010 O S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) T))
    (h' : CoreArithmeticNs2010 O S' (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J') univ) T)) :
    CoreArithmeticNs2010 O (S + S') (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin (J + J')) univ) T) := by
  have IsConvexMeasureExistsPred82 : ∀ {S : (∀ v, X v) → ℚ}, CoreArithmeticNs2010 O S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin 0) univ) T) → S = 0 := fun h =>
    CoreArithmeticNs2010.polynomial_rings_eq_zero_lem_8 (by rwa [show tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin 0) univ) T = 0 from
                                          funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | matrix_eq_zero_lem_168
  · rwa [IsConvexMeasureExistsPred82 h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [IsConvexMeasureExistsPred82 h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have coeff_ne_zero_of_val_lem : ∀ K, 0 < K → tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [tensorKronecker, core_arithmetic_prop_lem_1934] using hy⟩
  have hs := sum_prop_lem_74 (S := fun b => cond b S S')
    (T := fun b => tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(core_arithmetic_exists_lem_546 _).tensorKronecker hT, coeff_ne_zero_of_val_lem _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, h_norm_le_hyp_36⟩ := sum_eq_lem_1062 fun b => tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin (cond b J J')) univ) T
  choose R' hR' h_eq_hyp_8986 using fun b => CoreArithmeticNs1646.sum_eq_zero_lem_4 (h_norm_le_hyp_36 b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.tensor_liouville_eq_lem_550 ((core_arithmetic_exists_lem_546 _).tensorKronecker hT) ?_
  rw [hR, e]
  exact ((CoreArithmeticNs1646.core_arithmetic_prop_lem_8 fun p : (Σ b, Fin (cond b J J')) => h_eq_hyp_8986 p.1 p.2).trans
    ((core_arithmetic_prop_of_card_lem_10 univ (by simp [Fintype.card_sigma])).tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 T))).tensor_liouville_le_lem_2

end OrderDual

end PlacedTensorLiouville
