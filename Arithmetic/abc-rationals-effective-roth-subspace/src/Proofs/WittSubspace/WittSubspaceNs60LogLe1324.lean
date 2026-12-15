import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceComplexNsFinitePlaceWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceComplexNsInfPlaceExp

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open NumberField Module _root_.AbcStatement

theorem log_le_lem_1324 (n : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef n := Real.log_nonneg (le_max_left _ _)

theorem exp_abs_le_lem_24 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (Arithmetic2.artinGaloisDef n) := by
  rw [Arithmetic2.artinGaloisDef, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem log_abs_le_lem_16 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : Arithmetic2.artinGaloisDef m ≤ Arithmetic2.artinGaloisDef n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem log_le_of_abs_lem_24 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : Arithmetic2.artinGaloisDef n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem matrix_linear_le_of_exp_abs_lem_2 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    Arithmetic2.artinGaloisDef n ≤ E := by
  simpa using log_le_of_abs_lem_24 (Real.one_le_exp hE) h

theorem log_abs_le_lem_66 (m n : ℤ) : Arithmetic2.artinGaloisDef (m * n) ≤ Arithmetic2.artinGaloisDef m + Arithmetic2.artinGaloisDef n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [Arithmetic2.artinGaloisDef, Arithmetic2.artinGaloisDef, Arithmetic2.artinGaloisDef, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem log_abs_eq_lem_2 {w : ℕ} (hw : 1 ≤ w) : Arithmetic2.artinGaloisDef (w : ℤ) = Real.log w := by
  rw [Arithmetic2.artinGaloisDef, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem discr_abs_le_lem_18 : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)

theorem log_height_eq_zero_lem_14 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simpa [Arithmetic2.artinGaloisDef] using ExplicitBounds.WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140 (F := F) 0

private theorem exp_le_of_inf_place_lem_16 (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem witt_subspace_le_lem_990 (x : 𝓞 F) : ht (x : F) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  have h := ExplicitBounds.WittSubspaceComplexNs.inf_place_log_prop_of_ideal_norm_ideal_lem F x 1 one_ne_zero
  have h_mem_hyp_2074 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [h_mem_hyp_2074, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    ExplicitBounds.WittSubspaceComplexNs.logNorm, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (log_height_ne_zero_lem_4 x)) (exp_le_of_inf_place_lem_16 x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem witt_subspace_eq_lem_1250 {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = ExplicitBounds.WittSubspaceComplexNs.logNorm x :=
  ExplicitBounds.WittSubspaceComplexNs.log_abs_le_lem_58 _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem finrank_le_lem_26 (x : 𝓞 F) : Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic2.artinGaloisDef, log_height_eq_zero_lem_14]
  · exact witt_subspace_eq_lem_1250 hx ▸ (ExplicitBounds.WittSubspaceComplexNs.finrank_le_lem_138 x hx).2

theorem inf_place_log_prop_of_sum_lem_2 (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [witt_subspace_eq_lem_1250 hx, ExplicitBounds.WittSubspaceComplexNs.inf_place_log_eq_of_sum_lem x hx]

theorem inf_place_exp_le_lem_8 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (exp_le_of_inf_place_lem_16 x w).trans (Real.exp_le_exp.2 h),
    ExplicitBounds.WittSubspaceComplexNs.witt_subspace_le_of_inf_place_exp_lem_4 x hL⟩

theorem witt_subspace_le_lem_138 (n : ℤ) (x : 𝓞 F) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (n • x) ≤ Arithmetic2.artinGaloisDef n + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  rw [zsmul_eq_mul, ← ExplicitBounds.WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140 (F := F)]
  exact ExplicitBounds.WittSubspaceComplexNs.polynomial_rings_le_lem_316 _ _

theorem matrix_linear_le_lem_1440 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((w : 𝓞 F) * x) := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem card_sum_le_lem_26 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (g i) ≤ B) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_height_eq_zero_lem_14, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (g a)) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [ExplicitBounds.WittSubspaceComplexNs.witt_subspace_le_lem_850 (g a) (∑ i ∈ s, g i)]

theorem inf_place_exp_le_of_ideal_norm_lem (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) * t w :=
  ExplicitBounds.WittSubspaceComplexNs.inf_place_exp_le_of_ideal_norm_lem_2 I hI t ht hN

def InfPlaceFinrankLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧ ∀ x y : 𝓞 F,
  Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x * y) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ∧
  Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x + y) ≤ max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y) + 1 ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (-x) = Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ∧
  0 ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ∧
  (y ≠ 0 → Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y) ∧
  ht (x : F) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ∧ Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ∧
  (x ≠ 0 → Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (n : 𝓞 F) = Arithmetic2.artinGaloisDef n

theorem finrank_lt_lem_84 : InfPlaceFinrankLogStruct4 := fun _ _ _ =>
  ⟨discr_abs_le_lem_18, fun x y => ⟨ExplicitBounds.WittSubspaceComplexNs.polynomial_rings_le_lem_316 x y, ExplicitBounds.WittSubspaceComplexNs.witt_subspace_le_lem_850 x y,
    ExplicitBounds.WittSubspaceComplexNs.combinatorics_graph_eq_lem_1380 x, log_height_ne_zero_lem_4 x, ExplicitBounds.WittSubspaceComplexNs.finrank_le_lem_80 x y, witt_subspace_le_lem_990 x,
    finrank_le_lem_26 x, inf_place_log_prop_of_sum_lem_2 x, fun _ hL => inf_place_exp_le_lem_8 x hL, ExplicitBounds.WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140⟩⟩

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
