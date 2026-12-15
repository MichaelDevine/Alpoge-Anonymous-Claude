module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.OrderDual

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem core_arithmetic_eq_lem_5674 [Nonempty V] (T : (∀ v, Y v) → ℚ) : CoreArithmeticNs1646 (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [tensorLiouvilleDef_120]⟩

theorem sum_prop_lem_92 {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : ι → (∀ v, Y v) → ℚ} (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i)
    (h : ∀ i, CoreArithmeticNs1646 (S i) (T i)) :
    CoreArithmeticNs1646 (∑ i, S i) (∑ i, T i) := by
  refine (CoreArithmeticNs1646.sum_prop_lem_48 h).trans (CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v z => if z.1 = μ v z.2 then 1 else 0)
    (fun _ z => z.2) fun z => ?_)
  simp only [sum_eq_lem_1718, IsSumEqPred8, eq_rec_constant, Finset.sum_apply, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, Fintype.prod_boole, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hT : T i (fun v => (z v).2) = 0
  · simp [hT]
  · simp [hμ i _ hT]

theorem sum_eq_of_abs_lem_6 {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : TensorLiouvilleNs44 θ acc J H S T)
    (φ : ι → (∀ v, X' v) → ∀ v, X v) (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i))
    (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, CoreArithmeticNs1646 Q T → CoreArithmeticNs1646 (∑ i, fun x => Q (φ i x) * m i x) T') :
    TensorLiouvilleNs44 θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, Z, hc, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) b, (∀ y, |f y| ≤ b) →
      ∀ x, |∑ i, f (φ i x) * (m i x : ℝ)| ≤ b * M :=
    fun f b hf x => (abs_sum_le_sum_abs _ _).trans <| by
      simp only [abs_mul, ← mul_sum]
      grw [sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf (φ i x)) (abs_nonneg _),
        ← mul_sum, hM]
      exact (abs_nonneg _).trans (hf (φ (Classical.arbitrary ι) x))
  refine ⟨κ, _, fun k x => ∑ i, R k (φ i x) * m i x, c, fun x => ∑ i, Z (φ i x) * w i x, hc,
    fun k => ?_, fun x => ?_⟩
  · obtain ⟨⟨q, hq, h_ne_zero_hyp_4, hz⟩, hb⟩ := hR k
    refine ⟨⟨q, hq, h_ne_zero_hyp_4.trans (le_mul_of_one_le_right (by linarith [(hR k).1.matrix_linear_le_lem_14]) hM1), ?_⟩,
      fun x => by push_cast; exact key _ _ hb x⟩
    convert hres _ hz using 1
    ext x; simp [Finset.sum_apply, mul_sum, mul_assoc]
  · convert key _ _ h x using 2
    simp only [Finset.sum_apply, hw]; push_cast
    simp only [sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]

def IsSumProdMemPred2 {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem core_arithmetic_eq_of_sum_lem_56 (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    tensorPower n (S + R) = ∑ s : Finset (Fin n), fun x => IsSumProdMemPred2 s S x * IsSumProdMemPred2 sᶜ R x := by
  ext x; simp [tensorPower, IsSumProdMemPred2, Finset.sum_apply, Fintype.prod_add]

theorem exp_abs_le_of_sum_lem_2 (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(IsSumProdMemPred2 sᶜ R x : ℝ)| ≤ Real.exp (sum_le_lem_8 R * n) := by
  simp only [IsSumProdMemPred2, Rat.cast_prod, abs_prod]
  rw [mul_comm, Real.exp_nat_mul]
  calc _ = ∏ i, (1 + |(R fun v => x v i : ℝ)|) := by
        rw [Fintype.prod_add]; simp
    _ ≤ ∏ _i : Fin n, Real.exp (sum_le_lem_8 R) := by
        gcongr with i
        exact (add_comm _ _).trans_le <| (Real.add_one_le_exp _).trans <| Real.exp_le_exp.2 <|
          single_le_sum (f := fun y => |(R y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ _)
    _ = _ := by simp

def CoreArithmeticNs1634 (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem CoreArithmeticNs1634.sum_prop_lem_56 {T R : (∀ v, X v) → ℚ} (h : CoreArithmeticNs1634 T R) {n : ℕ}
    {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, CoreArithmeticNs1646 (Q s) fun x => IsSumProdMemPred2 s T x * IsSumProdMemPred2 sᶜ R x) :
    CoreArithmeticNs1646 (∑ s, Q s) (tensorPower n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [core_arithmetic_eq_of_sum_lem_56]
  refine sum_prop_lem_92 (fun v y => univ.filter fun i => μ v (y i)) (fun s y hy v => ?_) hQ
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
  ext i; by_cases hi : i ∈ s
  · simp [hi, hT _ (prod_ne_zero_iff.1 h1 i hi) v]
  · simp [hi, hR _ (prod_ne_zero_iff.1 h2 i (by simpa)) v]

theorem core_arithmetic_eq_lem_21802 {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    IsSumProdMemPred2 (univ.map a) S x = tensorPower k S fun v j => x v (a j) := by
  simp [IsSumProdMemPred2, tensorPower, prod_map]

theorem core_arithmetic_eq_lem_574 {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : CoreArithmeticNs1646 Q (tensorPower k T)) :
    CoreArithmeticNs1646 (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * IsSumProdMemPred2 (univ.map a)ᶜ R x)
      fun x => IsSumProdMemPred2 (univ.map a) T x * IsSumProdMemPred2 (univ.map a)ᶜ R x := by
  refine (CoreArithmeticNs1646.sub' (fun v x => ((fun j => x (a j)), x)) fun _ => rfl).trans <|
    (hQ.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _)).trans <| CoreArithmeticNs1646.sub' (fun v p => Function.extend a p.1 p.2) fun p => ?_
  simp only [tensorKronecker, core_arithmetic_eq_lem_21802, a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  congr; ext v
  exact (Function.extend_apply' _ _ _ (by simpa using hi)).symm

def card_le_lem_910 (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => IsSumProdMemPred2 s S x * if s.card = k then IsSumProdMemPred2 sᶜ R x else 0

theorem core_arithmetic_prop_of_sum_lem_34 (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    tensorPower n (S + R) x = ∑ k : Fin (n + 1), card_le_lem_910 n k S R x := by
  rw [core_arithmetic_eq_of_sum_lem_56]; simp only [card_le_lem_910, Finset.sum_apply]; rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single ⟨s.card, by simpa [Nat.lt_succ_iff] using card_le_univ s⟩] <;> simp +contextual
  exact fun b hb h => (hb (Fin.ext h).symm).elim

theorem CoreArithmeticNs1634.exp_prop_lem_14 [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : CoreArithmeticNs1634 T R) (hR : Integral R)
    {n k : ℕ} (hk : k ≤ n) {θ acc J H : ℝ} (hA : TensorLiouvilleNs44 θ acc J H (tensorPower k S) (tensorPower k T)) :
    TensorLiouvilleNs44 θ (acc * Real.exp (sum_le_lem_8 R * n)) J (H * Real.exp (sum_le_lem_8 R * n)) (card_le_lem_910 n k S R)
      (tensorPower n (T + R)) := by
  let a : Finset (Fin n) → Fin k ↪ Fin n := fun s =>
    if hs : s.card = k then (s.orderEmbOfFin hs).toEmbedding else Fin.castLEEmb hk
  have ha : ∀ s : Finset (Fin n), s.card = k → univ.map (a s) = s := fun s hs => by
    simp only [a, hs, dite_true, map_orderEmbOfFin_univ]
  let m : Finset (Fin n) → (∀ v, Fin n → X v) → ℚ := fun s x =>
    if s.card = k then IsSumProdMemPred2 sᶜ R x else 0
  choose f hf using hR
  have := sum_eq_of_abs_lem_6 hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j)) m
    (fun s x => ⟨if s.card = k then ∏ i ∈ sᶜ, f fun v => x v i else 0, by
      by_cases hs : s.card = k <;> simp [m, hs, IsSumProdMemPred2, hf]⟩)
    (Real.one_le_exp (by unfold sum_le_lem_8; positivity))
    (fun x => (sum_le_sum fun s _ => by by_cases hs : s.card = k <;> simp [m, hs]).trans
      (exp_abs_le_of_sum_lem_2 n R x))
    fun Q hQ => h.sum_prop_lem_56 fun s => ?_
  · convert this using 1
    ext x; simp only [card_le_lem_910, Finset.sum_apply]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.card = k
    · simp only [m, hs, if_true, ← core_arithmetic_eq_lem_21802, ha s hs]
    · simp [m, hs]
  · by_cases hs : s.card = k
    · simpa [m, hs, ha s hs] using core_arithmetic_eq_lem_574 (a s) R hQ
    · convert core_arithmetic_eq_lem_5674 (X := fun v => Fin n → X v) (Y := fun v => Fin n → X v) _ using 1
      ext x; simp [m, hs]

theorem card_prop_lem_28 [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (k : ℕ) (θ : ℝ) : TensorLiouvilleNs44 θ 0 (Fintype.card (∀ v, X v)) (sum_le_lem_8 T ^ k) S (tensorPower k T) := by
  classical
  have hq : ∀ x₀ : ∀ v, X v, CoreArithmeticNs2092 (sum_le_lem_8 T ^ k) (fun x => if x = x₀ then 1 else 0) (tensorPower k T) :=
    fun x₀ => CoreArithmeticNs1646.core_arithmetic_eq_lem_5864 (CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (T := tensorPower 0 T) (fun v y => if y = x₀ v then 1 else 0)
      (fun _ _ => Fin.elim0) fun x => by
      simp [apply_ite Int.cast, Fintype.prod_boole, tensorPower, funext_iff])
      (by simpa [sum_le_lem_8] using CoreArithmeticNs2092.core_arithmetic_prop_of_abs_lem_12 hT h0 (fun y => single_le_sum (f := fun y => |(T y : ℝ)|)
        (fun _ _ => abs_nonneg _) (mem_univ y)) k.zero_le)
  refine ⟨_, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨hq x₀, fun x => ?_⟩, fun x => by simp [apply_ite (Rat.cast (K := ℝ))]⟩
  by_cases hx : x = x₀ <;> simp [hx, (hq x₀).matrix_linear_le_lem_14, zero_le_one.trans (hq x₀).matrix_linear_le_lem_14]

end PlacedTensorLiouville.OrderDual
