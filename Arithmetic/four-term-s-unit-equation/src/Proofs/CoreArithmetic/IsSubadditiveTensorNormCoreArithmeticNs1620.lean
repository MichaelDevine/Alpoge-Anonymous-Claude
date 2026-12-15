module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEq

@[expose] public section

open Finset

namespace PlacedTensorLiouville.IsSubadditiveTensorNorm

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def CoreArithmeticNs1620 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, CoreArithmeticNs2092 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace CoreArithmeticNs1620

theorem sum_prop_of_exp_lem {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (matrix_eq_zero_lem_168 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, CoreArithmeticNs2092 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : CoreArithmeticNs1620 J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), matrix_eq_zero_lem_168, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : CoreArithmeticNs1620 J H S T) (matrix_eq_zero_lem_168 : J ≤ J') (hH : H ≤ H') : CoreArithmeticNs1620 J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans matrix_eq_zero_lem_168, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem core_arithmetic_eq_lem_5864 (h : CoreArithmeticNs1620 J H S T) (h' : CoreArithmeticNs2092 H' T U) : CoreArithmeticNs1620 J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.matrix_linear_le_lem_14) h'.matrix_linear_le_lem_14)⟩⟩

theorem core_arithmetic_eq_lem_3610 (h : CoreArithmeticNs1620 J H S T) (h' : CoreArithmeticNs1646 T U) : CoreArithmeticNs1620 J H S U := by
  simpa using h.core_arithmetic_eq_lem_5864 (h'.core_arithmetic_exists_lem_390 le_rfl)

theorem core_arithmetic_prop_lem_12 (h : CoreArithmeticNs1620 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    CoreArithmeticNs1620 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(CoreArithmeticNs1646.sub' g fun _ => rfl).core_arithmetic_eq_lem_5864 (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, CoreArithmeticNs1620 (J i) (H i) (S i) (T i)) : CoreArithmeticNs1620 (∏ i, J i) (∏ i, H i) (sum_eq_lem_390 S) (sum_eq_lem_390 T) := by
  choose n R hn hS hR using h
  refine sum_prop_of_exp_lem (fun t : ∀ i, Fin (n i) => sum_eq_lem_390 fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨CoreArithmeticNs2092.sum_eq_lem_390 fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [sum_eq_lem_390, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [sum_eq_lem_390, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem tensorPower (h : CoreArithmeticNs1620 J H S T) (n : ℕ) : CoreArithmeticNs1620 (J ^ n) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  simpa [core_arithmetic_eq_lem_15606] using CoreArithmeticNs1620.sum_eq_lem_390 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem tensorKronecker {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1620 J H S T) (h' : CoreArithmeticNs1620 J' H' S' T') :
    CoreArithmeticNs1620 (J * J') (H * H') (tensorKronecker S S') (tensorKronecker T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine sum_prop_of_exp_lem (fun t : Fin n × Fin n' => tensorKronecker (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.tensorKronecker (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [tensorKronecker, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [tensorKronecker, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.matrix_linear_le_lem_14)

variable [Nonempty V]

theorem core_arithmetic_eq_lem_18900 {A : Type} [Fintype A] [DecidableEq A] (h : TensorRestricts S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ CoreArithmeticNs1620 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.core_arithmetic_exists_lem_170
  obtain ⟨R, hS, hR⟩ := h.sum_eq_zero_lem_4
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, sum_le_lem_8 ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => abs_le_lem_658 _
  have h_le_hyp_1782 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, sum_le_lem_8 ((q : ℚ)⁻¹ • R a), by linarith, sum_prop_of_exp_lem (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => sum_le_lem_8 ((q : ℚ)⁻¹ • R a)) (fun _ _ => abs_le_lem_658 _) (mem_univ a)
    linarith [abs_le_lem_2458 ((q : ℚ)⁻¹ • R a) x]

theorem card_prod_exists_lem (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ CoreArithmeticNs1620 (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine core_arithmetic_eq_lem_18900 ((TensorRestricts.tensor_liouville_prop_lem_2 S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : TensorRestricts (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := TensorRestricts.prod_eq_lem (fun _ _ => 1) hT
  exact TensorRestricts.trans (TensorRestricts.sub' (fun _ x => (x, ())) fun x => by simp [tensorKronecker]) ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker h1)

theorem core_arithmetic_prop_of_exp_lem (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ Real.exp (η * m))
    (h : TensorRestricts (tensorPower m S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, CoreArithmeticNs1620 (K * Real.exp (η * n)) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := core_arithmetic_eq_lem_18900 h
  obtain ⟨H₀, h_step_hyp_334, h₀⟩ := card_prod_exists_lem S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le h_step_hyp_334 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := core_arithmetic_exists_lem_1370 l m r S
  have IsConvexMeasureExistsPred82 : CoreArithmeticNs1646 (tensorKronecker (tensorPower r T) (tensorPower l (tensorPower m T))) (tensorPower (l * m + r) T) :=
    ((core_arithmetic_eq_lem_16848 _ _).1.trans ((core_arithmetic_eq_lem_826 T l m).2.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _))).trans (core_arithmetic_eq_lem_15122 T _ _).2
  refine ((((h₀.tensorPower r).tensorKronecker (h₁.tensorPower l)).core_arithmetic_eq_lem_3610 IsConvexMeasureExistsPred82).core_arithmetic_prop_lem_12 (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg matrix_eq_zero_lem_168 l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end CoreArithmeticNs1620

end PlacedTensorLiouville.IsSubadditiveTensorNorm
