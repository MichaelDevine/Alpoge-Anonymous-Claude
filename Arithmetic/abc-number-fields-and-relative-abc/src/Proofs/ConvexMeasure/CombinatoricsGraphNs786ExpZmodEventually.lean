module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
public import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786ConvexMeasureExists
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open CoreArithmeticNs3666

theorem exp_zmod_eventually_lem (z : ℝ) : Loc (MatrixLinearNs370.expDef z 0) := ⟨_, MatrixLinearNs370.convex_measure_eventually_lem_32 z 0⟩

theorem convex_measure_le_lem_3542 {z : ℝ} (hz : 0 ≤ z) : absMeasurableDef (CoreArithmeticInjNs2.map (MatrixLinearNs370.expDef z 0)) (expDef_50 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := MatrixLinearNs370.exp_abs_le_lem_14 (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => MatrixLinearNs370.expDef z 0 ω ∈ S) (I : Set CombinatoricsGraphNs16) := fun ω ω' e => by
    simp only [MatrixLinearNs370.convex_measure_iff_lem_274.2 hI e]
  have card : ((ConvexMeasurePiNs.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [ConvexMeasurePiNs.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (ConvexMeasurePiNs.box z : Set ℤ) ∩ S = ((ConvexMeasurePiNs.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (measurable_eq_lem_70 (exp_zmod_eventually_lem z)) MeasurableSet.of_discrete, ConvexMeasurePiNs.convex_measure_eq_lem_438,
    ncard_eq_lem_20 (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← MatrixLinearNs370.abs_eq_lem_698 dep] at this
  simpa [card_abs_prod_le_lem, ConvexMeasurePiNs.box, Set.preimage] using this

theorem exp_zmod_exists_lem (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → towerBound → ZMod q, (MatrixLinearNs1134 fun ω α => E α ω) ∧
    (0 ≤ z → (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (MatrixLinearNs370.expDef z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := exp_le_lem_536 (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := ConvexMeasureIndexNs.zmod_exists_lem_42 (q := q) (Z := fun _ : Unit => MatrixLinearNs370.expDef z 0) fun _ => exp_zmod_eventually_lem z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [ConvexMeasureIndexNs.convex_measure_eq_lem_4870 (Z := fun ω => MatrixLinearNs370.expDef z 0 ω % (q : ℤ)) ((exp_zmod_eventually_lem z).comp (· % (q : ℤ)))]
  refine (convex_measure_le_lem_2026 _ ((expDef_50 z).map (· % (q : ℤ))) _).trans ?_
  linarith [ConvexMeasureIndexNs.convex_measure_le_of_measurable_lem_20 (exp_zmod_eventually_lem z) (· % (q : ℤ)) (expDef_50 z), convex_measure_le_lem_3542 hz, exp_le_lem_552 z hq]

abbrev IsConvexMeasureLePred (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem log_le_lem_1144 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < IsConvexMeasureLePred J ∧ IsConvexMeasureLePred J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [IsConvexMeasureLePred, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev IsDisjointAbsPrimeEventuallyPred (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimeStruct104 (A : MatrixLinearNs110) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n (IsConvexMeasureLePred J) Λ

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeStruct104 A n J Λ)

open Classical in
def ConvexMeasureNs256 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ) (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) : Prop :=
  A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * MatrixLinearNs370.lo (IsConvexMeasureLePred J) l * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J) * z + Real.log J ^ C ∧
    (schemes_curves_prop_lem_1272.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * IsDisjointAbsPrimeEventuallyPred J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16), MatrixLinearNs1134 E →
      ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I → MatrixLinearNs370.convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev ackermannBound (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)
abbrev IsPrimeSumMemPred (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, MatrixLinearNs370.lo (IsConvexMeasureLePred J) l * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)

structure ConvexMeasureNs1294 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) : Prop where
  abs_le_lem_2164 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  IsAbsExistsPred204 : ∃ 𝒥 : PrimeStruct104 A n J Λ, (∀ P h h', (𝒥 P h h').IsCardZmodLePred ∧ @ζ P = @absDef_114 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → MatrixLinearNs370.ConvexMeasureNs40 J z L →
      ∃ y schemes_curves_prop_lem_1272, ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272

structure PrimeStruct70 (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : towerBound → ℤ) (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.integrable_integral_eq_of_tendsto_lem| ≤ 4 * Real.log J ^ 2
  convex_measure_le_lem_1566 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  val_fld_382 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ schemes_curves_prop_lem_1272 →
    ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun ω α => E α ω) →
    (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.primeDef_126 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : towerBound → ℤ} {y : A.M.F} {schemes_curves_prop_lem_1272 : Finset ℕ}

theorem ConvexMeasureNs256.computable_exists_lem_38 (h : ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272) : y.ConvexMeasureNs78 (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem ConvexMeasureNs256.zmodZmodDef (h : ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ schemes_curves_prop_lem_1272)
    {E : Unit → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hat : (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.primeDef_126 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (E ()) := (MatrixLinearNs370.convex_measure_iff_lem_316.1 hE).1 ()
  obtain ⟨I, hI⟩ := h_exp_le_hyp_114.1.mvpoly_poly_eq_lem_28 hL
  have IsConvexMeasureEqPred148 : DependsOn (E ()) (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.fst (hI e)
  have matrixLinearDef_724 : DependsOn L (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set CombinatoricsGraphNs16) := fun _ _ e => by simp only [IsConvexMeasureEqPred148 e, matrixLinearDef_724 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I h_exp_le_hyp_114 (MatrixLinearNs370.convex_measure_iff_lem_274.1 IsConvexMeasureEqPred148) (MatrixLinearNs370.convex_measure_iff_lem_274.1 matrixLinearDef_724) ?_
  rw [← MatrixLinearNs370.abs_eq_lem_698 dep]
  exact (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem convex_measure_eq_of_sum_lem_2 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (MatrixLinearNs370.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (MatrixLinearNs370.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem core_arithmetic_eventually_lem_2 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have convexMeasureDef_696 : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem ConvexMeasureNs1294.convex_measure_exists_lem_72 {c : ℝ} (hA : d.IsLogLePred30 c) {b : ℕ} {ζ} (h : ConvexMeasureNs1294 d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : MatrixLinearNs370.ConvexMeasureNs40 J z L) : ∃ y schemes_curves_prop_lem_1272 err,
      (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊Real.log J ^ (b + 5)⌋₊) ∧ PrimeStruct70 d c b C J (ackermannBound J Λ) ζ j z L y schemes_curves_prop_lem_1272 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, val_fld_128⟩ := log_le_lem_1144 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ∧ MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.core_arithmetic_eq_lem_236
  choose y₀ h_step_hyp_53768 lift using fun l => h l j z L hz hz' size
  choose y₁ fin convexMeasureDef_462 ht₁ sum_ne_zero_of_abs_lem using fun l : Λ =>
    convex_measure_exists_lem_386 d (lift l).1 (lift l).computable_exists_lem_38 (MatrixLinearNs370.lo (IsConvexMeasureLePred J) l).toNNReal
  have coe : ∀ l : Λ, ((MatrixLinearNs370.lo (IsConvexMeasureLePred J) l).toNNReal : ℝ) = MatrixLinearNs370.lo (IsConvexMeasureLePred J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at convexMeasureDef_462 ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have h_card_le_hyp_382 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have sum_eq_lem_2612 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_card_le_hyp_382 hm))
  have range := core_arithmetic_eventually_lem_2 ht b h_card_le_hyp_382
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, primeZmodDef_6, sum⟩ := card_exists_lem_64 d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (convexMeasureDef_462 l).core_arithmetic_le_lem_78 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion h_step_hyp_53768, err, ⟨sum.fin, primeZmodDef_6.core_arithmetic_le_lem_78 range⟩, ?_, sum.convex_measure_le_lem_1566, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).integrable_integral_eq_of_tendsto_lem| ≤ 2 := fun l => by
      have := (FilteredRingGrading.abs_le_lem_2170 (CoreArithmeticNs1618.convex_measure_eq_lem_1214 A) _ _).trans (sum_ne_zero_of_abs_lem l)
      rwa [FilteredRingGrading.integral_le_lem_12, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).integrable_integral_eq_of_tendsto_lem) Finset.univ, sum_eq_lem_2612 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := sum_eq_lem_2612 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)] at all
    have matrix_linear_le_lem_536 : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion h_step_hyp_53768).card : ℝ) ≤ ∑ l, ((h_step_hyp_53768 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((sum_eq_lem_2612 (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).convex_measure_eq_of_zmod_lem_578 E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (MatrixLinearNs370.lo (IsConvexMeasureLePred J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).combinatorics_graph_eq_lem_6112 E u v hE
    have one : ∀ l : Λ, dist (A.primeDef_126 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((MatrixLinearNs370.lo (IsConvexMeasureLePred J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans ((one_mul _).trans_le (sum_ne_zero_of_abs_lem l))
      have red := (lift l).zmodZmodDef hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).convex_measure_eq_of_zmod_lem_578 E _ _ hE]
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have defect : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.convex_measure_le_lem_1566 P
      gcongr
    rw [(hζ P h₁ h₂).2, absDef_114, convex_measure_eq_of_sum_lem_2]
    linarith [sum_eq_lem_2612 (by positivity) one]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
