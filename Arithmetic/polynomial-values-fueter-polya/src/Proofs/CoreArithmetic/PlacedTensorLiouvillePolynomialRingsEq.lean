module

public import Proofs.CoreArithmetic.OrderDualCoreArithmeticEq

@[expose] public section

open Finset

namespace PlacedTensorLiouville

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : TensorLiouvilleNs156}

omit [∀ v, Fintype (X v)] in
theorem CoreArithmeticNs2010.polynomial_rings_eq_zero_lem_8 {S : (∀ v, X v) → ℚ} (h : CoreArithmeticNs2010 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, IsConvexMeasureExistsPred82⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have h_eq_hyp_6708 : tensorPower (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [tensorPower]
  have hz := IsConvexMeasureExistsPred82 fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [h_eq_hyp_6708] at hz
  simp only [IsTensorLiouvillePropPred8, tensorLiouvilleDef_120, mul_zero, tensorPower, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem exp_prop_lem_6 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : CoreArithmeticNs2010 O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.CoreArithmeticNs3494 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      TensorLiouvilleNs44 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower k S) (tensorPower k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := abs_le_lem_658 T
  refine ⟨r + sum_le_lem_8 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (card_prop_lem_28 _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((exp_le_of_log_prime_lem ht k).trans (by gcongr; linarith))
    rw [card_eq_lem_40, Nat.cast_pow]
    refine (exp_le_of_log_prime_lem hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem CoreArithmeticNs1634.core_arithmetic_prop_lem_1092 {S T R : (∀ v, X v) → ℚ} (hA : CoreArithmeticNs1634 T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : CoreArithmeticNs2010 O S T) : CoreArithmeticNs2010 O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := exp_prop_lem_6 hT h0 h
  have hρ := abs_le_lem_658 R
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 hTR (r + sum_le_lem_8 R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + sum_le_lem_8 R) (by linarith)).core_arithmetic_eq_lem_264
    ((O.core_arithmetic_le_lem_5686 1).core_arithmetic_eq_lem_264 (O.core_arithmetic_le_lem_5686 (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := TensorLiouvilleNs44.polynomial_rings_eq_lem_4 (θ := θ) (acc := 0) (S := tensorPower n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => card_le_lem_910 n k S R)
    (c := fun _ => θ) (fun x => by simp [core_arithmetic_prop_of_sum_lem_34, mul_sum])
    fun k => hA.exp_prop_lem_14 hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (exp_le_lem_484 (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem sum_mem_lem_2108 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_prop_lem_88 {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (idealDef_180 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (matrix_linear_ne_zero_lem_350 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) :
    CoreArithmeticNs2010 O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, CoreArithmeticNs2010 O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 (sum_mem_lem_2108 _ (hint _)) (by simpa using TensorRestricts.core_arithmetic_eq_lem_114 _)
    | insert j s hj ih =>
      refine ih.trans (sum_mem_lem_2108 _ (hint _)) ?_
      have h_prod_mem_hyp_4 : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := sum_mem_lem_2108 univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_prod_mem_hyp_4] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_prod_mem_hyp_4,
        piecewise_eq_of_notMem _ _ _ hj]
      refine CoreArithmeticNs1634.core_arithmetic_prop_lem_1092 ⟨fun v x => μ v x = some j, matrix_linear_ne_zero_lem_350 j, fun x hx v core_arithmetic_eq_lem_15176 => ?_⟩ (hT j).1 (hT j).2
        (sum_mem_lem_2108 _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((matrix_linear_ne_zero_lem_350 i x hx v).symm.trans core_arithmetic_eq_lem_15176))
      · exact Option.some_ne_none j (core_arithmetic_eq_lem_15176.symm.trans (idealDef_180 i x hx v))
  simpa using key univ

def IsCoreArithmeticEqPred2836 {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem core_arithmetic_ne_zero_lem_618 : CoreArithmeticNs1646 (IsCoreArithmeticEqPred2836 o g S) S :=
  CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [IsCoreArithmeticEqPred2836, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem core_arithmetic_eq_lem_14380 {z : ∀ v, Option ι × A v} (h : IsCoreArithmeticEqPred2836 o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun core_arithmetic_eq_lem_15176 => h (ite_eq_right fun core_arithmetic_eq_lem_7230 => core_arithmetic_eq_lem_15176 (core_arithmetic_eq_lem_7230 v))

theorem sum_ne_zero_lem_74 (a : ∀ v, A v) : IsCoreArithmeticEqPred2836 o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem sum_prop_lem_112 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) : CoreArithmeticNs2010 O (∑ i, S i) (sum_eq_of_has_deriv_lem T) := by
  have hD : Integral (sum_eq_of_has_deriv_lem T) := Integral.sum_eq_of_has_deriv_lem fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => IsCoreArithmeticEqPred2836 none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => IsCoreArithmeticEqPred2836 (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => core_arithmetic_ne_zero_lem_618.witt_subspace_eq_lem_48 (hT i).1
  have back : ∀ i, TensorRestricts (T i) (T' i) := fun i =>
    TensorRestricts.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', sum_ne_zero_lem_74, Function.update_self]
  have main : CoreArithmeticNs2010 O (∑ i, S' i) (∑ i, T' i) :=
    sum_prop_lem_88 (fun _ z => z.1) (fun i => core_arithmetic_ne_zero_lem_618.witt_subspace_eq_lem_48 (hS i))
      (fun i => ⟨hT' i, (back i).matrix_linear_ne_zero_lem_18 (hT i).2⟩) (fun _ _ => core_arithmetic_eq_lem_14380) (fun _ _ => core_arithmetic_eq_lem_14380)
      fun i => ((h i).tensor_liouville_eq_lem_550 (hT' i) (back i)).core_arithmetic_eq_lem_11912 (hT' i) core_arithmetic_ne_zero_lem_618.tensor_liouville_le_lem_2
  refine (main.tensor_liouville_eq_lem_550 hD (TensorRestricts.sum_prop_lem_48 fun i => core_arithmetic_ne_zero_lem_618.tensor_liouville_le_lem_2)).core_arithmetic_eq_lem_11912 hD ?_
  refine TensorRestricts.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', sum_ne_zero_lem_74]

theorem sum_prop_lem_74 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) :
    CoreArithmeticNs2010 O (∑ i, S i) (sum_eq_of_has_deriv_lem T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := core_arithmetic_lt_lem_66 (val_iff_lem_392 u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (sum_prop_lem_112 (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).abs_eq_lem_10 q).abs_eq_lem_10 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem core_arithmetic_prop_lem_1092 {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : CoreArithmeticNs2010 O S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) T)) (h' : CoreArithmeticNs2010 O S' (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J') univ) T)) :
    CoreArithmeticNs2010 O (S + S') (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, CoreArithmeticNs2010 O R (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin 0) univ) T) → R = 0 := fun hR =>
    CoreArithmeticNs2010.polynomial_rings_eq_zero_lem_8 (Subsingleton.elim (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := sum_prop_lem_74 (S := fun b => cond b S S') (T := fun b => tensorKronecker (core_arithmetic_prop_lem_1934 (A := A b) univ) T)
    (fun b => ⟨(core_arithmetic_exists_lem_546 _).tensorKronecker hT, core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_664 _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.tensor_liouville_eq_lem_550 ((core_arithmetic_exists_lem_546 _).tensorKronecker hT) (CoreArithmeticNs1646.tensor_liouville_le_lem_2 ?_)
  obtain ⟨D, hD, hres⟩ := sum_eq_lem_1062 fun b => tensorKronecker (core_arithmetic_prop_lem_1934 (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).sum_eq_zero_lem_4
  have hsplit : sum_eq_of_has_deriv_lem (fun b => tensorKronecker (core_arithmetic_prop_lem_1934 (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (CoreArithmeticNs1646.core_arithmetic_prop_lem_8 fun p : Σ b, A b => hRT p.1 p.2).trans ((core_arithmetic_prop_of_card_lem_10 univ (by simp [A])).tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 T))

end OrderDual

end PlacedTensorLiouville
