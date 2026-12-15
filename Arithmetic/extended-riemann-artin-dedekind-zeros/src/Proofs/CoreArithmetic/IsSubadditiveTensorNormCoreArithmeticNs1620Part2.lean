module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.IsSubadditiveTensorNorm

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def CoreArithmeticNs1620 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, CoreArithmeticNs2092 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace CoreArithmeticNs1620

theorem sum_prop_of_exp_lem {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (matrix_eq_zero_lem_168 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, CoreArithmeticNs2092 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : CoreArithmeticNs1620 J H S T := by
  exact ⟨_, R ∘ (Fintype.equivFin τ).symm, matrix_eq_zero_lem_168, hS.trans (Equiv.sum_comp _ R).symm, fun i => hR _⟩

theorem mono (h : CoreArithmeticNs1620 J H S T) (matrix_eq_zero_lem_168 : J ≤ J') (hH : H ≤ H') : CoreArithmeticNs1620 J' H' S T := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn.trans matrix_eq_zero_lem_168, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem core_arithmetic_eq_lem_5864 (h : CoreArithmeticNs1620 J H S T) (h' : CoreArithmeticNs2092 H' T U) : CoreArithmeticNs1620 J (H * H') S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  refine ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ?_⟩⟩
  exact ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.matrix_linear_le_lem_14)

theorem core_arithmetic_eq_lem_3610 (h : CoreArithmeticNs1620 J H S T) (h' : CoreArithmeticNs1646 T U) : CoreArithmeticNs1620 J H S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn, hS, fun t => ⟨(hR t).1.core_arithmetic_eq_lem_3610 h', (hR t).2⟩⟩

theorem core_arithmetic_prop_lem_12 (h : CoreArithmeticNs1620 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    CoreArithmeticNs1620 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => by simp [hS, Finset.sum_apply],
    fun t => ⟨(CoreArithmeticNs1646.sub' g fun _ => rfl).core_arithmetic_eq_lem_5864 (hR t).1, fun x => (hR t).2 _⟩⟩

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, CoreArithmeticNs1620 (J i) (H i) (S i) (T i)) : CoreArithmeticNs1620 (∏ i, J i) (∏ i, H i) (sum_eq_lem_390 S) (sum_eq_lem_390 T) := by
  choose n R hn hS hR using h
  refine sum_prop_of_exp_lem (τ := ∀ i, Fin (n i)) (fun f => PlacedTensorLiouville.sum_eq_lem_390 fun i => R i (f i)) ?_ ?_
    fun f => ⟨CoreArithmeticNs2092.sum_eq_lem_390 fun i => (hR i (f i)).1, fun z => ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr
    exact hn _
  · funext z
    simp only [PlacedTensorLiouville.sum_eq_lem_390, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [PlacedTensorLiouville.sum_eq_lem_390, Rat.cast_prod, abs_prod]
    gcongr
    exact (hR _ _).2 _

protected theorem tensorPower (h : CoreArithmeticNs1620 J H S T) (n : ℕ) : CoreArithmeticNs1620 (J ^ n) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  exact (CoreArithmeticNs1620.sum_eq_lem_390 (ι := Fin n) fun _ => h).mono (by simp) (by simp)

protected theorem tensorKronecker {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1620 J H S T) (h' : CoreArithmeticNs1620 J' H' S' T') :
    CoreArithmeticNs1620 (J * J') (H * H') (tensorKronecker S S') (tensorKronecker T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine sum_prop_of_exp_lem (τ := Fin n × Fin n') (fun p => PlacedTensorLiouville.tensorKronecker (R p.1) (R' p.2)) ?_ ?_
    fun p => ⟨(hR p.1).1.tensorKronecker (hR' p.2).1, fun z => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  · funext z
    simp only [PlacedTensorLiouville.tensorKronecker, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [PlacedTensorLiouville.tensorKronecker, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.matrix_linear_le_lem_14)

variable [Nonempty V]

theorem core_arithmetic_eq_lem_18900 {A : Type} [Fintype A] [DecidableEq A] (h : TensorRestricts S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ CoreArithmeticNs1620 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, h_ne_zero_hyp_4, hz⟩ := h.core_arithmetic_exists_lem_170
  obtain ⟨R, hR, hRT⟩ := hz.sum_eq_zero_lem_4
  have polynomial_rings_eq_lem_1442 : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, sum_le_lem_8 (R a) := sum_nonneg fun a _ => abs_le_lem_658 _
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨H + ∑ a, sum_le_lem_8 (R a), by linarith, sum_prop_of_exp_lem (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_
    fun a => ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ polynomial_rings_eq_lem_1442]; exact hRT a⟩, fun x => ?_⟩⟩
  · rw [← Finset.smul_sum, ← hR, inv_smul_smul₀ polynomial_rings_eq_lem_1442]
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ polynomial_rings_eq_lem_774)
    _ ≤ sum_le_lem_8 (R a) := single_le_sum (fun y _ => abs_nonneg ((R a y : ℚ) : ℝ)) (mem_univ x)
    _ ≤ ∑ b, sum_le_lem_8 (R b) := single_le_sum (fun b _ => abs_le_lem_658 (R b)) (mem_univ a)
    _ ≤ _ := by linarith

theorem card_prod_exists_lem (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ CoreArithmeticNs1620 (Fintype.card (∀ v, X v)) H S T := by
  classical
  have h1 := TensorRestricts.prod_eq_lem (X := fun _ => Unit) (fun _ _ => (1 : ℚ)) hT
  have h2 : TensorRestricts S (core_arithmetic_prop_lem_1934 (A := ∀ v, X v) univ) := TensorRestricts.tensor_liouville_prop_lem_2 S id fun x _ => ⟨x, rfl⟩
  exact core_arithmetic_eq_lem_18900 ((TensorRestricts.sub' (fun v x => (x, ())) fun x => by simp [tensorKronecker]).trans (h2.tensorKronecker h1))

theorem core_arithmetic_prop_of_exp_lem (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (matrix_eq_zero_lem_168 : (J : ℝ) ≤ Real.exp (η * m))
    (h : TensorRestricts (tensorPower m S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, CoreArithmeticNs1620 (K * Real.exp (η * n)) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  obtain ⟨H₀, h_step_hyp_334, h₀⟩ := card_prod_exists_lem S hT
  obtain ⟨H₁, hH₁, h₁⟩ := core_arithmetic_eq_lem_18900 h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le h_step_hyp_334 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := core_arithmetic_exists_lem_1370 l m r S
  refine ((((h₀.tensorPower r).tensorKronecker (h₁.tensorPower l)).core_arithmetic_prop_lem_12 (fun v y => (g₀ v y, g₁ v y)) hg).core_arithmetic_eq_lem_3610
    (by rw [add_comm]; exact ((CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _).tensorKronecker (core_arithmetic_eq_lem_826 T l m).2).trans (core_arithmetic_eq_lem_15122 T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) matrix_eq_zero_lem_168 l).trans
        (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end CoreArithmeticNs1620

end PlacedTensorLiouville.IsSubadditiveTensorNorm
