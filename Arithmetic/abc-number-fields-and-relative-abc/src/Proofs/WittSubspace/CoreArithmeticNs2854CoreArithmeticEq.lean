import Proofs.CoreArithmetic.CoreArithmeticNs2854Over
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs18
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsCoreArithmeticEqPred2106 : Prop := ArtinGaloisNs1008 → IsCoreArithmeticEqPred2042
def IsCoreArithmeticEqPred2034 : Prop := WittSubspaceNs340
def IsCoreArithmeticEqPred906 : Prop := IsCoreArithmeticEqPred2042 → HeightTransfer
def IsCoreArithmeticEqPred2202 : Prop := IsAbsSumEqZeroPred
def IsCoreArithmeticEqPred412 : Prop := WittSubspaceNs398
def IsCoreArithmeticEqPred912 : Prop := IsCoreArithmeticMemPred48
def IsCoreArithmeticEqPred1906 : Prop := CombinatoricsGraphNs1022
def IsCoreArithmeticEqPred1944 : Prop := ConvexMeasureNs428
def IsCoreArithmeticEqPred2834 : Prop := IsCoreArithmeticEqPred2042 → HeightTransfer → WittSubspaceNs398 → CombinatoricsGraphNs330
def IsCoreArithmeticEqPred570 : Prop := IsCoreArithmeticEqPred2042 → HeightTransfer → WittSubspaceNs398 → IsCoreArithmeticMemPred48 → CombinatoricsGraphNs726
def IsCoreArithmeticEqPred982 : Prop := IsCoreArithmeticEqPred2042 → WittSubspaceNs340 → IsInjSumZmodNePred
def IsCoreArithmeticEqPred988 : Prop := IsCoreArithmeticEqPred2042 → WittSubspaceNs398 → IsInjSumZmodNePred → WittSubspaceNs660
def IsCoreArithmeticEqPred830 : Prop := IsCoreArithmeticEqPred2042 → HeightTransfer → WittSubspaceNs398 → IsCoreArithmeticEqPred1860
def IsCoreArithmeticEqPred244 : Prop := CoreArithmeticNs1316
def IsCoreArithmeticEqPred2920 : Prop := IsCoreArithmeticEqPred2042 → HeightTransfer → CoreArithmeticNs1316 → IsCardExistsPred28
def IsCoreArithmeticEqPred870 : Prop := HeightTransfer → IsCardExistsPred28 → CoreArithmeticNs3658
def IsCoreArithmeticEqPred2442 : Prop := CoreArithmeticNs142
def IsCoreArithmeticEqPred2400 : Prop := WittSubspaceNs398 → IsCoreArithmeticMemPred48 → CoreArithmeticNs2028
def IsCoreArithmeticEqPred458 : Prop := CoreArithmeticStruct148
def IsCoreArithmeticEqPred316 : Prop := IsCardLePred136
def IsCoreArithmeticEqPred2608 : Prop := ArtinGaloisNs1008 → IsPrimeExistsPred232

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open scoped NumberField BigOperators
open NumberField Arithmetic2.WittSubspaceNs70

namespace WittSubspaceNs340

variable {F : Type} [Field F] [NumberField F]

theorem log_le_lem_992 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem log_exp_iff_lem_4 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_exp_iff_lem_8 (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (log_exp_iff_lem_4 t)

theorem witt_subspace_le_lem_774 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (log_exp_iff_lem_4 a).le)

theorem combinatorics_graph_le_lem_412 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (log_exp_iff_lem_4 _).ne' (log_exp_iff_lem_4 _).ne']
  refine Real.log_le_log (log_exp_iff_lem_4 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (witt_subspace_le_lem_774 (house_nonneg _))

theorem combinatorics_graph_le_lem_2784 (x y : 𝓞 F) : logHeightFinrankDef_2 (x + y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y + 1 := by
  unfold logHeightFinrankDef_2
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (log_exp_iff_lem_4 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (log_exp_iff_lem_4 _) (log_exp_iff_lem_4 _)).ne',
          Real.log_mul (log_exp_iff_lem_4 _).ne' (log_exp_iff_lem_4 _).ne']
    _ ≤ _ := by linarith

theorem combinatorics_graph_eq_lem_1380 (x : 𝓞 F) : logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x := by
  unfold logHeightFinrankDef_2
  push_cast
  simp only [house, map_neg, norm_neg]

theorem finrank_abs_le_lem_6 (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem log_ne_zero_lem_22 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (log_le_lem_992 _) (Nat.cast_nonneg _)

theorem finrank_le_lem_330 (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold logNorm Arithmetic2.artinGaloisDef logHeightFinrankDef_2
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (log_exp_iff_lem_4 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (finrank_abs_le_lem_6 (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem witt_subspace_le_lem_1132 {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : logNorm x ≤ logNorm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold logNorm Arithmetic2.artinGaloisDef
  refine div_le_div_of_nonneg_right (Real.log_le_log (log_exp_iff_lem_4 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem witt_subspace_le_lem_958 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    logHeightFinrankDef_2 (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold logHeightFinrankDef_2
  rw [log_exp_iff_lem_8, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem discr_abs_le_lem_34 : 0 ≤ finrankLogDef_16 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold finrankLogDef_16 discrFinrankLogDef_4
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem card_sum_le_lem_26 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, logHeightFinrankDef_2 (f i) ≤ X) : logHeightFinrankDef_2 (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((log_exp_iff_lem_8 _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold logHeightFinrankDef_2
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (log_exp_iff_lem_4 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem abs_sum_prod_le_lem_4 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, logHeightFinrankDef_2 (f i) ≤ X) : logHeightFinrankDef_2 (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, logHeightFinrankDef_2 (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := witt_subspace_le_lem_958 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [combinatorics_graph_le_lem_412 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end WittSubspaceNs340

open WittSubspaceNs340 in
theorem witt_subspace_eq_lem_2440 : IsCoreArithmeticEqPred2034 := by
  intro F _ _ x y
  exact ⟨log_ne_zero_lem_22 x, finrank_le_lem_330 x, combinatorics_graph_le_lem_412 x y, combinatorics_graph_le_lem_2784 x y, combinatorics_graph_eq_lem_1380 x,
    fun hy hxy => witt_subspace_le_lem_1132 hy hxy, fun N X hX hN => witt_subspace_le_lem_958 N hX hN,
    discr_abs_le_lem_34, fun f X hX hf => ⟨card_sum_le_lem_26 f hX hf, abs_sum_prod_le_lem_4 f hf⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

section

open scoped NNReal BigOperators
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem core_arithmetic_eq_of_prime_lem_22 {g : Nat.Primes → ℝ} {X : ℝ} (h : IsPadicValLogPrimeLePred g X) {k : ℝ}
    (hk : 0 ≤ k) : IsPadicValLogPrimeLePred (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem core_arithmetic_prop_of_prime_lem_48 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : IsPadicValLogPrimeLePred g X) (hX : X ≤ X') :
    IsPadicValLogPrimeLePred g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem polynomial_rings_eq_lem_4544 : IsCoreArithmeticEqPred906 := by
  intro mk A n S y y' hy hy'
  obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
  obtain ⟨h_eq_hyp_1952, h_step_hyp_52312, h_eq_hyp_4446⟩ := hy'
  have hc := S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have hR : (1 : ℝ) ≤ S.CombinatoricsGraphNs470 := by exact_mod_cast S.one_le
  have hη := S.val_fld_6058
  obtain ⟨hcol, hdist, hip⟩ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.box y y' S.CombinatoricsGraphNs470 S.one_le polynomial_rings_eq_lem_7266 h_eq_hyp_1952 ly h_step_hyp_52312
  have CoreArithmeticNs646 := A.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
  have h_eq_hyp_8604 := A.convex_measure_eq_zero_lem_348 h_eq_hyp_1952
  have h_eq_hyp_7242 := A.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952)
  have diff_on_diff_exists_lem_8 : Real.log (2 * S.CombinatoricsGraphNs470) ≤ 2 * S.CombinatoricsGraphNs470 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have ideal_iff_lem_88 : S.c₀ * S.CombinatoricsGraphNs470 * Real.log (2 * S.CombinatoricsGraphNs470) ≤ S.coreArithmeticDef_2634 := by
    calc S.c₀ * S.CombinatoricsGraphNs470 * Real.log (2 * S.CombinatoricsGraphNs470) ≤ S.c₀ * S.CombinatoricsGraphNs470 * (2 * S.CombinatoricsGraphNs470) := by gcongr
      _ = S.coreArithmeticDef_2634 := by rw [CoreArithmeticNs106.coreArithmeticDef_2634]; ring
  have h_le_hyp_696 : 0 ≤ S.coreArithmeticDef_2634 := by rw [CoreArithmeticNs106.coreArithmeticDef_2634]; positivity
  have hX : IsPadicValLogPrimeLePred (fun ℓ => A.B.suppSumDef ℓ y y') (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) := core_arithmetic_prop_of_prime_lem_48 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h_dvd_hyp_98 : 0 < 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).prop_fld_698 hdist (core_arithmetic_eq_of_prime_lem_22 hX (k := 8 * S.CombinatoricsGraphNs470) (by positivity)) h_dvd_hyp_98
  have m₃ := (mk S).prop_fld_698 hip (core_arithmetic_eq_of_prime_lem_22 hX (k := 4 * S.CombinatoricsGraphNs470) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.CombinatoricsGraphNs470 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634)) / (8 * S.CombinatoricsGraphNs470 * S.η) =
        2 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.CombinatoricsGraphNs470 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634)) / (4 * S.CombinatoricsGraphNs470 * S.η) =
        2 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) / S.η := by
      field_simp
    rw [e₈, e₄, CoreArithmeticNs106.coreArithmeticDef_1400, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have matrix_linear_mem_lem_1702 : S.mvpoly_poly_eq_lem_4 ^ 2 = 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := Real.sq_sqrt h_dvd_hyp_98.le
    have h_le_hyp_9902 : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.primeDef_126 P y) (y := A.primeDef_126 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, ConvexMeasureReductionNs.convex_measure_eq_lem_3584] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') ^ 2 + S.mvpoly_poly_eq_lem_4 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_le_hyp_9902]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights

variable {A : ConvexMeasureReductionNs} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma abs_sum_eq_lem_14 (S : CoreArithmeticNs106 A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma abs_sum_le_lem_60 (S : CoreArithmeticNs106 A n) (c : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.prop_fld_2326
  have step : polynomialRingsDef_1168 S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold polynomialRingsDef_1168
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold matrixMatrixDef_4
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_step_hyp_3412 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_step_hyp_3412 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_step_hyp_3412 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => abs_sum_eq_lem_14 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma abs_sum_le_lem_230 (S : CoreArithmeticNs106 A n) (a b : σ × Fin n → ℝ≥0) :
    tac_step_4 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := abs_sum_le_lem_60 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.prop_fld_2326; positivity
  unfold tac_step_4
  by_cases h0 : 0 ≤ polynomialRingsDef_1168 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma sum_le_lem_564 (S : CoreArithmeticNs106 A n) (a : σ × Fin n → ℝ≥0) :
    tac_step_4 S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.prop_fld_2326
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : tac_step_4 S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (abs_sum_le_lem_230 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma core_arithmetic_eq_zero_lem_1068 (S : CoreArithmeticNs106 A n) (a : σ × Fin n → ℝ≥0) : tac_step_4 S a a = 0 := by
  simp [tac_step_4, polynomialRingsDef_1168]

theorem core_arithmetic_eq_lem_5214 : IsCoreArithmeticEqPred2202 := fun S _ _ _ a b =>
  ⟨abs_sum_le_lem_230 S a b, sum_le_lem_564 S a, core_arithmetic_eq_zero_lem_1068 S a⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_25586 : IsCoreArithmeticEqPred2834 := by
  intro h_step_hyp_55342 h_le_hyp_5486 h_step_hyp_29500 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_step_hyp_55342 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.card_exists_fld (L.and (L.and hR hR') (h_le_hyp_5486 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w b P E) ≤ e' := h2.2 E hE
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_step_hyp_29500 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, matrix_linear_mem_lem_2736, val_fld_1074⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.tensor_liouville_le_lem_2 P).M.F, |norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have h_step_hyp_16176 : |norm_integral_eq_of_measurable_lem y - tac_step_4 S a 0| ≤ e := by
    rw [← A.convex_measure_eq_lem_3584 P y, ← hna]
    exact (key _ _).trans d1
  have h_eq_hyp_8354 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.IsConvexMeasureExistsPred2 w u P E).integrable_integral_eq_of_tendsto_lem = 0 →
      dist (A.primeDef_126 P x) (S.IsConvexMeasureExistsPred2 w u P E) ≤ c → |x.integrable_integral_eq_of_tendsto_lem| ≤ c := fun x c u hu hx => by
    have t := FilteredRingGrading.abs_le_lem_2170 h_sum_hyp_258 (A.primeDef_126 P x) (S.IsConvexMeasureExistsPred2 w u P E)
    rw [A.convex_measure_eq_lem_1674, hu, sub_zero] at t
    exact t.trans hx
  have h_step_hyp_56996 := h_eq_hyp_8354 y e a matrix_linear_mem_lem_2736 d1
  have h_eq_hyp_6142 := h_eq_hyp_8354 y' e' b hmb d2
  have IsSumZmodLePred8 : dist (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ dist y y' := by
    simpa using (A.convex_measure_le_lem_2554 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_step_hyp_16176, h_step_hyp_56996⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.primeDef_126 P y) (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w a P E) (S.IsConvexMeasureExistsPred2 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have h_eq_hyp_6284 := A.convex_measure_le_lem_922 P y y'
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass_2), ← val_fld_1074]
    have core_arithmetic_le_lem_4728 := abs_le_lem_896 (A.primeDef_126 P y) (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w b P E)
    have core_arithmetic_le_lem_2850 := abs_le_lem_896 (S.IsConvexMeasureExistsPred2 w b P E) (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E)
    rw [convex_measure_eq_lem_500 (S.IsConvexMeasureExistsPred2 w b P E) (A.primeDef_126 P y), convex_measure_eq_lem_500 (S.IsConvexMeasureExistsPred2 w b P E) (S.IsConvexMeasureExistsPred2 w a P E), hnb] at core_arithmetic_le_lem_2850
    rw [A.convex_measure_eq_lem_3584] at core_arithmetic_le_lem_4728
    have hg : 0 ≤ tac_step_4 S b 0 := Real.sqrt_nonneg _
    have m1 : norm_integral_eq_of_measurable_lem y * dist (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w b P E) ≤ e' * norm_integral_eq_of_measurable_lem y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (convex_measure_eq_zero_lem_728 _)
    have log_sum_prod_exists_lem : tac_step_4 S b 0 * dist (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E) ≤ e * tac_step_4 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have abelian_heights_eq_lem_2914 : e' * norm_integral_eq_of_measurable_lem y ≤ e' * (tac_step_4 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_step_hyp_16176).2]) matrix_linear_eq_zero_lem_1192
    have mvpoly_poly_tot_deg_le_lem_206 : |y.integrable_integral_eq_of_tendsto_lem * y'.integrable_integral_eq_of_tendsto_lem| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul h_step_hyp_56996 h_eq_hyp_6142 (abs_nonneg _) ((abs_nonneg _).trans h_step_hyp_56996)
    have mvpolyPolyDef_950 := abs_le.1 core_arithmetic_le_lem_4728
    have core_arithmetic_eq_lem_9840 := abs_le.1 core_arithmetic_le_lem_2850
    have prop_fld_68 := abs_le.1 mvpoly_poly_tot_deg_le_lem_206
    rw [abs_le]
    constructor <;> nlinarith [mvpolyPolyDef_950.1, mvpolyPolyDef_950.2, core_arithmetic_eq_lem_9840.1, core_arithmetic_eq_lem_9840.2, prop_fld_68.1, prop_fld_68.2]
  · have hc : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
      rw [show y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) from rfl, A.convex_measure_eq_lem_7690, ← A.convex_measure_eq_lem_1674 P y]
      rfl
    have hz : (S.IsConvexMeasureExistsPred2 w a P E).matrix_linear_eq_lem_3254 = S.IsConvexMeasureExistsPred2 w a P E := by
      rw [show (S.IsConvexMeasureExistsPred2 w a P E).matrix_linear_eq_lem_3254 = (S.IsConvexMeasureExistsPred2 w a P E).convex_measure_eq_lem_126 (-(S.IsConvexMeasureExistsPred2 w a P E).integrable_integral_eq_of_tendsto_lem) from rfl, matrix_linear_mem_lem_2736,
        neg_zero]
      simp
    rw [← A.convex_measure_eq_lem_3584 P y.matrix_linear_eq_lem_3254, hc, ← hna, ← hz]
    exact (key _ _).trans ((FilteredRingGrading.abs_le_lem_1176 h_sum_hyp_258 _ _).trans d1)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

theorem core_arithmetic_le_lem_6162 : IsCoreArithmeticEqPred458 := by
  intro X _ _ _ y z r e hr hd abelianHeightsDef_526 he
  have det_eq_lem_342 : norm_integral_eq_of_measurable_lem y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [abs_le_lem_16, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - norm_integral_eq_of_measurable_lem y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - norm_integral_eq_of_measurable_lem y), sq_nonneg (e ^ 2 / r)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end
