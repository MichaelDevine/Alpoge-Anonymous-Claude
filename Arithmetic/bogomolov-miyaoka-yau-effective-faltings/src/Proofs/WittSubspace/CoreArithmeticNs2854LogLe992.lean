import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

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

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := log_le_lem_992 _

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
