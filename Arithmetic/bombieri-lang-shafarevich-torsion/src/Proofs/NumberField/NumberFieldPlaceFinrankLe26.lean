import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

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

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := log_le_lem_526 _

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
