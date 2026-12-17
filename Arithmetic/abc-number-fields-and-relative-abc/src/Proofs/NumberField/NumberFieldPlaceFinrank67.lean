import Proofs.NumberField.NumberFieldNnrealCard3
import Proofs.NumberField.NumberFieldNnrealDefs
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegralFilterEq

namespace aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_10012 : Prop := AuxNs2340 → auxDef_9707
def auxDef_9685 : Prop := AuxNs2119
def auxDef_4231 : Prop := auxDef_9707 → AuxNs228
def auxDef_10429 : Prop := nnrealSumDef_8
def auxDef_2014 : Prop := AuxNs2398
def auxDef_4283 : Prop := nnrealDef_185
def auxDef_8987 : Prop := AuxNs6484
def auxDef_9206 : Prop := AuxNs1497
def auxDef_13188 : Prop := auxDef_9707 → AuxNs228 → AuxNs2398 → AuxNs2293
def auxDef_2794 : Prop := auxDef_9707 → AuxNs228 → AuxNs2398 → nnrealDef_185 → AuxNs4610
def auxDef_4632 : Prop := auxDef_9707 → AuxNs2119 → zmodDistSumDef
def auxDef_4670 : Prop := auxDef_9707 → AuxNs2398 → zmodDistSumDef → AuxNs3897
def auxDef_3949 : Prop := auxDef_9707 → AuxNs228 → AuxNs2398 → auxDef_8664
def auxDef_1321 : Prop := AuxNs2321
def auxDef_13580 : Prop := auxDef_9707 → AuxNs228 → AuxNs2321 → finsetCardDef_14
def auxDef_4121 : Prop := AuxNs228 → finsetCardDef_14 → AuxNs6281
def auxDef_11484 : Prop := AuxNs286
def auxDef_11274 : Prop := AuxNs2398 → nnrealDef_185 → AuxNs3463
def auxDef_2192 : Prop := distNnrealDef_2
def auxDef_1623 : Prop := cardDef_152
def auxDef_12208 : Prop := AuxNs2340 → auxDef_13802

end aux_sym_5167.aux_sym_10058.AuxNs4887

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open scoped NumberField BigOperators
open NumberField aux_sym_5167.aux_sym_349

namespace AuxNs2119

variable {F : Type} [Field F] [NumberField F]

theorem log_le_lem_526 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem aux_lt_lem_40 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem exp_log_iff_lem_4 (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (aux_lt_lem_40 t)

theorem aux_le_lem_6087 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (aux_lt_lem_40 a).le)

theorem aux_lem_4545 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  unfold aux_sym_2211
  rw [← Real.log_mul (aux_lt_lem_40 _).ne' (aux_lt_lem_40 _).ne']
  refine Real.log_le_log (aux_lt_lem_40 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (aux_le_lem_6087 (house_nonneg _))

theorem aux_le_lem_9496 (x y : 𝓞 F) : aux_sym_2211 (x + y) ≤ aux_sym_2211 x + aux_sym_2211 y + 1 := by
  unfold aux_sym_2211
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
        Real.log_le_log (aux_lt_lem_40 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (aux_lt_lem_40 _) (aux_lt_lem_40 _)).ne',
          Real.log_mul (aux_lt_lem_40 _).ne' (aux_lt_lem_40 _).ne']
    _ ≤ _ := by linarith

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_2211 (-x) = aux_sym_2211 x := by
  unfold aux_sym_2211
  push_cast
  simp only [house, map_neg, norm_neg]

theorem finrank_norm_le_lem_3 (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem aux_le_lem_7951 (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (log_le_lem_526 _) (Nat.cast_nonneg _)

theorem aux_le_lem_10065 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold aux_sym_4393 aux_sym_5167.aux_sym_17 aux_sym_2211
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (aux_lt_lem_40 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (finrank_norm_le_lem_3 (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem aux_le_lem_9031 {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : aux_sym_4393 x ≤ aux_sym_4393 y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold aux_sym_4393 aux_sym_5167.aux_sym_17
  refine div_le_div_of_nonneg_right (Real.log_le_log (aux_lt_lem_40 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem aux_le_lem_7478 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    aux_sym_2211 (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold aux_sym_2211
  rw [exp_log_iff_lem_4, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem aux_le_lem_7287 : 0 ≤ aux_sym_9469 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold aux_sym_9469 numberFieldFinrankLogDef_102
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem card_sum_le_lem_12 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, aux_sym_2211 (f i) ≤ X) : aux_sym_2211 (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((exp_log_iff_lem_4 _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold aux_sym_2211
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (aux_lt_lem_40 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem prod_le_lem_46 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, aux_sym_2211 (f i) ≤ X) : aux_sym_2211 (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, aux_sym_2211 (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := aux_le_lem_7478 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [aux_lem_4545 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end AuxNs2119

open AuxNs2119 in
theorem aux_lem_22709 : auxDef_9685 := by
  intro F _ _ x y
  exact ⟨aux_le_lem_7951 x, aux_le_lem_10065 x, aux_lem_4545 x y, aux_le_lem_9496 x y, aux_eq_lem_4033 x,
    fun hy hxy => aux_le_lem_9031 hy hxy, fun N X hX hN => aux_le_lem_7478 N hX hN,
    aux_le_lem_7287, fun f X hX hf => ⟨card_sum_le_lem_12 f hX hf, prod_le_lem_46 f hf⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

section

open scoped NNReal BigOperators
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_lem_6776 {g : Nat.Primes → ℝ} {X : ℝ} (h : aux_sym_2669 g X) {k : ℝ}
    (hk : 0 ≤ k) : aux_sym_2669 (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem aux_lem_11907 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : aux_sym_2669 g X) (hX : X ≤ X') :
    aux_sym_2669 g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem aux_sym_6893 : auxDef_4231 := by
  intro mk A n S y y' hy hy'
  obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
  obtain ⟨h_step_11047, h_step_46300, h_step_25515⟩ := hy'
  have hc := S.aux_sym_8186.nonneg
  have hR : (1 : ℝ) ≤ S.aux_sym_4644 := by exact_mod_cast S.one_le
  have hη := S.fld_2681
  obtain ⟨hcol, hdist, hip⟩ := S.aux_sym_8186.box.box y y' S.aux_sym_4644 S.one_le aux_sym_10730 h_step_11047 ly h_step_46300
  have aux_sym_1531 := A.aux_sym_3481 aux_sym_10730
  have h_step_49183 := A.aux_sym_3481 h_step_11047
  have h_step_41554 := A.aux_sym_3481 (aux_sym_10730.box h_step_11047)
  have aux_sym_5417 : Real.log (2 * S.aux_sym_4644) ≤ 2 * S.aux_sym_4644 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have aux_sym_6613 : S.c₀ * S.aux_sym_4644 * Real.log (2 * S.aux_sym_4644) ≤ S.aux_sym_9945 := by
    calc S.c₀ * S.aux_sym_4644 * Real.log (2 * S.aux_sym_4644) ≤ S.c₀ * S.aux_sym_4644 * (2 * S.aux_sym_4644) := by gcongr
      _ = S.aux_sym_9945 := by rw [AuxNs218.aux_sym_9945]; ring
  have h_step_2539 : 0 ≤ S.aux_sym_9945 := by rw [AuxNs218.aux_sym_9945]; positivity
  have hX : aux_sym_2669 (fun ℓ => A.B.aux_sym_139 ℓ y y') (2 * S.aux_sym_9049 + S.aux_sym_9945) := aux_lem_11907 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h_step_21241 : 0 < 8 * (S.aux_sym_4644 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.aux_sym_4644 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).fld_937 hdist (aux_lem_6776 hX (k := 8 * S.aux_sym_4644) (by positivity)) h_step_21241
  have m₃ := (mk S).fld_937 hip (aux_lem_6776 hX (k := 4 * S.aux_sym_4644) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.aux_sym_4644 * (2 * S.aux_sym_9049 + S.aux_sym_9945)) / (8 * S.aux_sym_4644 * S.η) =
        2 * (2 * S.aux_sym_9049 + S.aux_sym_9945) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.aux_sym_4644 * (2 * S.aux_sym_9049 + S.aux_sym_9945)) / (4 * S.aux_sym_4644 * S.η) =
        2 * (2 * S.aux_sym_9049 + S.aux_sym_9945) / S.η := by
      field_simp
    rw [e₈, e₄, AuxNs218.aux_sym_5341, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have aux_sym_6778 : S.aux_sym_79 ^ 2 = 8 * (S.aux_sym_4644 : ℝ) * S.η := Real.sq_sqrt h_step_21241.le
    have h_step_35349 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.auxDef_6224 P y) (y := A.auxDef_6224 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [aux_sym_10020.aux_sym_6129, AuxStruct6.aux_eq_lem_7953] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ^ 2 + S.aux_sym_79 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_step_35349]

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028

variable {A : AuxStruct6} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sum_eq_lem_545 (S : AuxNs218 A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma sum_le_lem_118 (S : AuxNs218 A n) (c : σ × Fin n → ℝ) :
    aux_decl_973 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.fld_2906
  have step : aux_decl_973 S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold aux_decl_973
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold aux_decl_156
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_step_2978 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_step_2978 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_step_2978 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sum_eq_lem_545 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma sum_le_of_nnreal_lem_18 (S : AuxNs218 A n) (a b : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := sum_le_lem_118 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.fld_2906; positivity
  unfold aux_sym_1573
  by_cases h0 : 0 ≤ aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma sum_le_of_nnreal_lem_5 (S : AuxNs218 A n) (a : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.fld_2906
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : aux_sym_1573 S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (sum_le_of_nnreal_lem_18 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma eq_zero_of_nnreal_lem_63 (S : AuxNs218 A n) (a : σ × Fin n → ℝ≥0) : aux_sym_1573 S a a = 0 := by
  simp [aux_sym_1573, aux_decl_973]

theorem aux_lem_6783 : auxDef_10429 := fun S _ _ _ a b =>
  ⟨sum_le_of_nnreal_lem_18 S a b, sum_le_of_nnreal_lem_5 S a, eq_zero_of_nnreal_lem_63 S a⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_10020

theorem aux_lem_33200 : auxDef_13188 := by
  intro h_step_49001 h_step_19766 h_step_26073 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_step_49001 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.aux_sym_7923 (L.and (L.and hR hR') (h_step_19766 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.auxDef_6224 P y) (S.aux_sym_283 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.auxDef_6224 P y') (S.aux_sym_283 w b P E) ≤ e' := h2.2 E hE
  have aux_sym_7719 : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_step_26073 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, aux_sym_10627, aux_sym_2022⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.aux_sym_81 P).M.F, |aux_sym_2804 x - aux_sym_2804 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have h_step_42243 : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have h_step_14260 : |aux_sym_2804 y - aux_sym_1573 S a 0| ≤ e := by
    rw [← A.aux_eq_lem_7953 P y, ← hna]
    exact (key _ _).trans d1
  have h_step_47938 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.aux_sym_283 w u P E).aux_sym_181 = 0 →
      dist (A.auxDef_6224 P x) (S.aux_sym_283 w u P E) ≤ c → |x.aux_sym_181| ≤ c := fun x c u hu hx => by
    have t := aux_sym_6440.dist_le_lem_339 h_step_42243 (A.auxDef_6224 P x) (S.aux_sym_283 w u P E)
    rw [A.aux_eq_lem_3563, hu, sub_zero] at t
    exact t.trans hx
  have h_step_50446 := h_step_47938 y e a aux_sym_10627 d1
  have h_step_35396 := h_step_47938 y' e' b hmb d2
  have aux_sym_10973 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ dist y y' := by
    simpa using (A.aux_lem_20003 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_step_14260, h_step_50446⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.aux_sym_283 w a P E) (S.aux_sym_283 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have h_step_36159 := A.aux_le_lem_2150 P y y'
    rw [aux_sym_6440.aux_eq_lem_6867 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.aux_sym_127), ← aux_sym_2022]
    have aux_sym_7635 := aux_le_lem_3977 (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.aux_sym_283 w b P E)
    have aux_sym_4725 := aux_le_lem_3977 (S.aux_sym_283 w b P E) (A.auxDef_6224 P y) (S.aux_sym_283 w a P E)
    rw [aux_sym_876 (S.aux_sym_283 w b P E) (A.auxDef_6224 P y), aux_sym_876 (S.aux_sym_283 w b P E) (S.aux_sym_283 w a P E), hnb] at aux_sym_4725
    rw [A.aux_eq_lem_7953] at aux_sym_7635
    have hg : 0 ≤ aux_sym_1573 S b 0 := Real.sqrt_nonneg _
    have m1 : aux_sym_2804 y * dist (A.auxDef_6224 P y') (S.aux_sym_283 w b P E) ≤ e' * aux_sym_2804 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (aux_sym_6881 _)
    have aux_sym_1112 : aux_sym_1573 S b 0 * dist (A.auxDef_6224 P y) (S.aux_sym_283 w a P E) ≤ e * aux_sym_1573 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have aux_sym_9946 : e' * aux_sym_2804 y ≤ e' * (aux_sym_1573 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_step_14260).2]) aux_sym_7719
    have aux_sym_8200 : |y.aux_sym_181 * y'.aux_sym_181| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul h_step_50446 h_step_35396 (abs_nonneg _) ((abs_nonneg _).trans h_step_50446)
    have aux_sym_7167 := abs_le.1 aux_sym_7635
    have aux_sym_4350 := abs_le.1 aux_sym_4725
    have aux_sym_725 := abs_le.1 aux_sym_8200
    rw [abs_le]
    constructor <;> nlinarith [aux_sym_7167.1, aux_sym_7167.2, aux_sym_4350.1, aux_sym_4350.2, aux_sym_725.1, aux_sym_725.2]
  · have hc : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
      rw [show y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) from rfl, A.aux_eq_lem_16622, ← A.aux_eq_lem_3563 P y]
      rfl
    have hz : (S.aux_sym_283 w a P E).aux_sym_2728 = S.aux_sym_283 w a P E := by
      rw [show (S.aux_sym_283 w a P E).aux_sym_2728 = (S.aux_sym_283 w a P E).aux_sym_366 (-(S.aux_sym_283 w a P E).aux_sym_181) from rfl, aux_sym_10627,
        neg_zero]
      simp
    rw [← A.aux_eq_lem_7953 P y.aux_sym_2728, hc, ← hna, ← hz]
    exact (key _ _).trans ((aux_sym_6440.dist_le_lem_184 h_step_42243 _ _).trans d1)

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

theorem aux_lem_30250 : auxDef_2192 := by
  intro X _ _ _ y z r e hr hd aux_sym_6612 he
  have aux_sym_9805 : aux_sym_2804 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_lem, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_lem, aux_eq_lem_14871, aux_sym_1725, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - aux_sym_2804 y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - aux_sym_2804 y), sq_nonneg (e ^ 2 / r)]

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end
