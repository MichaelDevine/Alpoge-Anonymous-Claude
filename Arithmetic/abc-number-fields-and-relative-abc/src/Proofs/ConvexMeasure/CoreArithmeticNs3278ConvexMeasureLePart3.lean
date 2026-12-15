import Proofs.ConvexMeasure.CombinatoricsGraphNs786ExpZmodEventually
import Proofs.CoreArithmetic.CoreArithmeticWindowsNsWindowsCoreArithmeticLe
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part3

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs3278
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

abbrev IsConvexMeasureLePred (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem log_le_lem_1144 {t : ℝ} (h : 3 ≤ t) : 0 < IsConvexMeasureLePred t ∧ IsConvexMeasureLePred t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [IsConvexMeasureLePred, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev IsConvexMeasureLePred94 (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem convex_measure_le_lem_3932 {b : ℕ} {t : ℝ} : t ^ b ≤ IsConvexMeasureLePred94 b t := Nat.le_ceil _
abbrev PrimeStruct104 (A : MatrixLinearNs110) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 →
      MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n (IsConvexMeasureLePred t) Λ

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeStruct104 A n J t Λ)

open Classical in
def ConvexMeasureNs256 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ) (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) : Prop :=
  A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * MatrixLinearNs370.lo (IsConvexMeasureLePred t) l * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t) * z + t ^ C ∧
    (schemes_curves_prop_lem_1272.card : ℝ) ≤ t⁻¹ ^ 5 * IsDisjointAbsPrimeEventuallyPred J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16), MatrixLinearNs1134 E →
      ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I → MatrixLinearNs370.convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤
          J⁻¹ ^ 4 →
      dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
          (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev ackermannBound (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t)
abbrev IsPrimeSumMemPred (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, MatrixLinearNs370.lo (IsConvexMeasureLePred t) l * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t)

structure ConvexMeasureNs1294 (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) : Prop where
  abs_le_lem_2164 : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  IsAbsExistsPred204 : ∃ 𝒥 : PrimeStruct104 A n J t Λ, (∀ P h h', (𝒥 P h h').IsCardZmodLePred ∧ @ζ P =
      @absDef_114 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * t ≤ z → z ≤ 2 * J → MatrixLinearNs370.ConvexMeasureNs40 J z L →
      ∃ y schemes_curves_prop_lem_1272, ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272

structure PrimeStruct70 (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : towerBound → ℤ) (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.integrable_integral_eq_of_tendsto_lem| ≤ 4 * t ^ 2
  convex_measure_le_lem_1566 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  val_fld_382 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ schemes_curves_prop_lem_1272 →
    ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun ω α => E α ω) →
    (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
             dist (A.primeDef_126 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : towerBound → ℤ} {y : A.M.F} {schemes_curves_prop_lem_1272 : Finset ℕ}

theorem ConvexMeasureNs256.computable_exists_lem_38 (h : ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272) : y.ConvexMeasureNs78 (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem ConvexMeasureNs256.zmodZmodDef (h : ConvexMeasureNs256 d 𝒥 C l j z L y schemes_curves_prop_lem_1272) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ schemes_curves_prop_lem_1272)
    {E : Unit → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hat : (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.primeDef_126 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5 := by
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (E ()) := (MatrixLinearNs370.convex_measure_iff_lem_316.1 hE).1 ()
  obtain ⟨I, hI⟩ := h_exp_le_hyp_114.1.mvpoly_poly_eq_lem_28 hL
  have IsConvexMeasureEqPred148 : DependsOn (E ()) (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.fst (hI e)
  have matrixLinearDef_724 : DependsOn L (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set CombinatoricsGraphNs16) := fun _ _ e => by
    simp only [IsConvexMeasureEqPred148 e, matrixLinearDef_724 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I h_exp_le_hyp_114 (MatrixLinearNs370.convex_measure_iff_lem_274.1 IsConvexMeasureEqPred148)
      (MatrixLinearNs370.convex_measure_iff_lem_274.1 matrixLinearDef_724) ?_
  rw [← MatrixLinearNs370.abs_eq_lem_698 dep]
  exact (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ⟨(), hω⟩).trans hat

theorem ConvexMeasureNs1294.convex_measure_exists_lem_72 {c : ℝ} (hA : d.IsLogLePred30 c) {b : ℕ} {ζ} (h : ConvexMeasureNs1294 d b C J t Λ ζ)
    (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : MatrixLinearNs370.ConvexMeasureNs40 J z L) : ∃ y schemes_curves_prop_lem_1272 err,
      (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊t ^ (b + 5)⌋₊) ∧
          PrimeStruct70 d c b C J t (ackermannBound t Λ) ζ j z L y schemes_curves_prop_lem_1272 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, val_fld_128⟩ := log_le_lem_1144 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ∧ MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.core_arithmetic_eq_lem_236
  choose y₀ h_step_hyp_53768 lift using fun l => h l j z L hz hz' size
  choose y₁ fin convexMeasureDef_462 ht₁ sum_ne_zero_of_abs_lem using fun l : Λ =>
    convex_measure_exists_lem_386 d (lift l).1 (lift l).computable_exists_lem_38 (MatrixLinearNs370.lo (IsConvexMeasureLePred t) l).toNNReal
  have coe : ∀ l : Λ, ((MatrixLinearNs370.lo (IsConvexMeasureLePred t) l).toNNReal : ℝ) = MatrixLinearNs370.lo (IsConvexMeasureLePred t) l :=
      fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at convexMeasureDef_462 ht₁
  have t₀ : 0 < t := by linarith
  have h_card_le_hyp_382 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have sum_eq_lem_2612 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m :=
      fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_card_le_hyp_382 hm))
  have range := core_arithmetic_eventually_lem_2 ht b h_card_le_hyp_382
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, primeZmodDef_6, sum⟩ := card_exists_lem_64 d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (convexMeasureDef_462 l).core_arithmetic_le_lem_78 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion h_step_hyp_53768, err, ⟨sum.fin, primeZmodDef_6.core_arithmetic_le_lem_78 range⟩, ?_, sum.convex_measure_le_lem_1566,
      fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).integrable_integral_eq_of_tendsto_lem| ≤ 2 := fun l => by
      have := (FilteredRingGrading.abs_le_lem_2170 (CoreArithmeticNs1618.convex_measure_eq_lem_1214 A) _ _).trans (sum_ne_zero_of_abs_lem l)
      rwa [FilteredRingGrading.integral_le_lem_12, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).integrable_integral_eq_of_tendsto_lem) Finset.univ, sum_eq_lem_2612 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) *
        (MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := sum_eq_lem_2612 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t)] at all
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
      (fun l => (MatrixLinearNs370.lo (IsConvexMeasureLePred t) l).toNNReal • fun q => if q.2 =
          (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).combinatorics_graph_eq_lem_6112 E u v hE
    have one : ∀ l : Λ, dist (A.primeDef_126 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((MatrixLinearNs370.lo (IsConvexMeasureLePred t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans ((one_mul _).trans_le (sum_ne_zero_of_abs_lem l))
      have red := (lift l).zmodZmodDef hL h₁ h₂ (fun hb =>
          hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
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

open PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs in
theorem convex_measure_prop_lem_702 {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * IsConvexMeasureLePred t < 1 - θ) (range : t ^ b ≤ J) (matrix_eq_zero_lem_168 : 2 ≤ J)
    (IsAbsExistsPred204 : Arithmetic2.ConvexMeasureBoxNs.ArtinGaloisNs1272 d (fun p _ _ _ 𝒥 => CoreArithmeticPrimeNs (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n,
        ConvexMeasureNs1294 d b C J t (core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        ConvexMeasureNs1612 (IsConvexMeasureLePred t) (core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b)) (IsConvexMeasureLePred94 b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, val_fld_128⟩ := log_le_lem_1144 ht
  have hL : 0 < t ^ b := by positivity
  have mem := combinatorics_graph_le_lem_624 h0 h1 hη val_fld_128 hL
  have pos : ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b), 0 < l :=
      fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := IsAbsExistsPred204 (core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩)
        (combinatorics_graph_le_lem_764 h0 hη val_fld_128 hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans
        (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' coreArithmeticDef_1396 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    core_arithmetic_exists_of_prime_card_lem (hKN P h.1 h.2).2 hη.le (core_arithmetic_eq_lem_16658 h0 h1 hη val_fld_128 hL small)
      (core_arithmetic_mem_lem_1272 h0 h1 hη val_fld_128 low (high.trans h.1)) (prime_card_le_lem_6 h0 h1 hη val_fld_128)
          (lam := (IsConvexMeasureLePred94 b t))
      fun l hl => (mem l hl).2.trans convex_measure_le_lem_3932
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤
      2 * J ^ 10 then absDef_114 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (card_sum_le_lem_120 h0 h1 hη val_fld_128).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [IsConvexMeasureLePred, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (coreArithmeticDef_1396 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end Arithmetic2.E.CoreArithmeticNs3278
