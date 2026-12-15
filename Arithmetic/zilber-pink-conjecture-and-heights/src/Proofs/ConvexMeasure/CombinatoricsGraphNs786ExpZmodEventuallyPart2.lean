module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart51
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIffPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786ConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open CoreArithmeticNs3666

theorem exp_zmod_eventually_lem (z : ℝ) : Loc (MatrixLinearNs370.expDef z 0) := by
  exact ⟨_, MatrixLinearNs370.convex_measure_eventually_lem_32 z 0⟩
theorem convex_measure_le_lem_3542 {z : ℝ} (hz : 0 ≤ z) : absMeasurableDef (CoreArithmeticInjNs2.map (MatrixLinearNs370.expDef z 0)) (expDef_50 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := MatrixLinearNs370.exp_abs_le_lem_14 (J := 0) le_rfl hz 0
  have hm := measurable_eq_lem_70 (exp_zmod_eventually_lem z)
  refine convex_measure_le_lem_2278 fun A => ?_
  have e := h A
  have c : (↑(ConvexMeasurePiNs.box z) ∩ A : Set ℤ) = ↑((ConvexMeasurePiNs.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← MatrixLinearNs370.abs_eq_lem_698 (I := I) (A := fun ω => MatrixLinearNs370.expDef z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [MatrixLinearNs370.convex_measure_iff_lem_274.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, ConvexMeasurePiNs.convex_measure_eq_lem_438,
    ncard_eq_lem_20 (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [ConvexMeasurePiNs.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem exp_zmod_exists_lem (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → towerBound → ZMod q,
    (MatrixLinearNs1134 fun ω α => E α ω) ∧
    (0 ≤ z → (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (MatrixLinearNs370.expDef z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := ConvexMeasureIndexNs.zmod_exists_lem_42 (σ := Unit) (q := q) fun _ => exp_zmod_eventually_lem z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := exp_le_lem_536 (u := q) (by exact_mod_cast hq)
  have hm := measurable_eq_lem_70 (exp_zmod_eventually_lem z)
  have e : (CoreArithmeticInjNs2.map fun ω (_ : Unit) => MatrixLinearNs370.expDef z 0 ω) =
      (CoreArithmeticInjNs2.map (MatrixLinearNs370.expDef z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : absMeasurableDef (CoreArithmeticInjNs2.map fun ω (_ : Unit) => MatrixLinearNs370.expDef z 0 ω)
      (Measure.pi fun _ => expDef_50 z) ≤ 0 := by
    rw [e, ← ConvexMeasurePiNs.convex_measure_eq_lem_7506]
    exact (discr_measurable_le_lem _ _ _).trans (convex_measure_le_lem_3542 hz)
  have := sum_le_lem_110 (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [ConvexMeasureIndexNs.convex_measure_le_lem_2346 (σ := Unit) (fun _ => exp_zmod_eventually_lem z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => expDef_50 z), exp_le_lem_552 z hq]

abbrev IsConvexMeasureLePred (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem log_le_lem_1144 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < IsConvexMeasureLePred J ∧ IsConvexMeasureLePred J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev IsDisjointAbsPrimeEventuallyPred (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimeStruct104 (A : MatrixLinearNs110) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n
    (IsConvexMeasureLePred J) Λ

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeStruct104 A n J Λ)

open Classical in
def ConvexMeasureNs256 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ) (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) : Prop :=
  A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * MatrixLinearNs370.lo (IsConvexMeasureLePred J) l * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J) * z +
      Real.log J ^ C ∧
    (schemes_curves_prop_lem_1272.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * IsDisjointAbsPrimeEventuallyPred J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16), MatrixLinearNs1134 E →
      ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I → MatrixLinearNs370.convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev ackermannBound (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)
abbrev IsPrimeSumMemPred (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, MatrixLinearNs370.lo (IsConvexMeasureLePred J) l * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)

structure ConvexMeasureNs1294 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) : Prop where
  abs_le_lem_2164 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  IsAbsExistsPred204 : ∃ 𝒥 : PrimeStruct104 A n J Λ, (∀ P h h', (𝒥 P h h').IsCardZmodLePred ∧ @ζ P = @absDef_114 _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → MatrixLinearNs370.ConvexMeasureNs40 J z L →
      ∃ y schemes_curves_prop_lem_1272, ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272

structure PrimeStruct70 (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : towerBound → ℤ) (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.integrable_integral_eq_of_tendsto_lem| ≤ 4 * Real.log J ^ 2
  convex_measure_le_lem_1566 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  val_fld_382 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ schemes_curves_prop_lem_1272 →
    ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun ω α => E α ω) →
    (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.primeDef_126 P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : towerBound → ℤ} {y : A.M.F} {schemes_curves_prop_lem_1272 : Finset ℕ}

theorem ConvexMeasureNs256.computable_exists_lem_38 (h : ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272) : y.ConvexMeasureNs78 (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem ConvexMeasureNs256.zmodZmodDef (h : ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ schemes_curves_prop_lem_1272)
    {E : Unit → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hat : (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.primeDef_126 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have val_fld_2826 : MatrixLinearNs1134 (E ()) := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_604 val_fld_2826.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I val_fld_2826 (MatrixLinearNs370.convex_measure_iff_lem_274.1 hI)
    (MatrixLinearNs370.convex_measure_iff_lem_274.1 hI') ?_
  rw [← MatrixLinearNs370.abs_eq_lem_698 (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem convex_measure_eq_of_sum_lem_2 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (MatrixLinearNs370.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (MatrixLinearNs370.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem core_arithmetic_eventually_lem_2 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) matrix_linear_exists_lem_1318]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg matrix_linear_exists_lem_1318 b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem ConvexMeasureNs1294.convex_measure_exists_lem_72 {c : ℝ} (hA : d.IsLogLePred30 c) {b : ℕ} {ζ} (h : ConvexMeasureNs1294 d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : MatrixLinearNs370.ConvexMeasureNs40 J z L) : ∃ y schemes_curves_prop_lem_1272 err,
      (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊Real.log J ^ (b + 5)⌋₊) ∧ PrimeStruct70 d c b C J (ackermannBound J Λ) ζ j z L y
        schemes_curves_prop_lem_1272 err := by
  obtain ⟨𝒥, h_measurable_hyp_16, lifts⟩ := h.IsAbsExistsPred204
  choose y schemes_curves_prop_lem_1272 hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.abs_le_lem_2164]
  have hη := log_le_lem_1144 h.abs_le_lem_2164
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have polynomial_rings_eq_lem_2634 : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ∧ MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (MatrixLinearNs370.lo (IsConvexMeasureLePred J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = MatrixLinearNs370.lo (IsConvexMeasureLePred J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' h_eq_hyp_1952 h_step_hyp_52312 h_eq_hyp_4446 h_step_hyp_62414 using fun l => convex_measure_exists_lem_386 d (hy l).1 (hy l).computable_exists_lem_38 (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := core_arithmetic_eventually_lem_2 h.abs_le_lem_2164 b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, val_fld_2586, hY⟩ := card_exists_lem_64 d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.abs_le_lem_2164]))) h_eq_hyp_1952
      (fun l => (h_step_hyp_52312 l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion schemes_curves_prop_lem_1272, err, ⟨hY.fin, val_fld_2586.mono hs⟩, ?_, hY.convex_measure_le_lem_1566, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).integrable_integral_eq_of_tendsto_lem| ≤ 2 := fun l => by
      simpa [FilteredRingGrading.integral_le_lem_12, (hy l).2.1] using
        (FilteredRingGrading.abs_le_lem_2170 (CoreArithmeticNs1618.convex_measure_eq_lem_1214 A) (y' l) (t l • y l)).trans (h_step_hyp_62414 l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (h_eq_hyp_4446 l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J)] at s
    rw [ackermannBound]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * IsDisjointAbsPrimeEventuallyPred J) = (Real.log J)⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := schemes_curves_prop_lem_1272))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (IsDisjointAbsPrimeEventuallyPred J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.primeDef_126 P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).zmodZmodDef size.core_arithmetic_eq_lem_236 h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem] at e
      have e' : dist (A.primeDef_126 P (y' l)) (t l • A.primeDef_126 P (y l)) ≤ 2 := by
        rw [← MatrixLinearNs110.convex_measure_eq_lem_6320]
        exact ((MatrixLinearNs110.convex_measure_le_lem_2554 (P := P)).dist_le_mul _ _).trans (by simpa using h_step_hyp_62414 l)
      rw [(𝒥 P h₁ h₂).convex_measure_eq_of_zmod_lem_578 E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 polynomial_rings_eq_lem_2634]
    rw [(h_measurable_hyp_16 P h₁ h₂).2]; unfold absDef_114; rw [convex_measure_eq_of_sum_lem_2]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).convex_measure_eq_of_zmod_lem_578 E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).combinatorics_graph_eq_lem_6112 E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.convex_measure_le_lem_1566 P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) polynomial_rings_eq_lem_2634)) (Real.sqrt_nonneg _))
end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
