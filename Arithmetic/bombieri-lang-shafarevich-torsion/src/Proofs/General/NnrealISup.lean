module

public import Proofs.Measure.MeasurePolyFilter

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033.AuxNs3471
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_5647 (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem aux_iff_lem_1379 (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ aux_sym_5647 δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [aux_sym_5647, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem aux_lem_24131 (hδ : 0 < δ) : Monotone (aux_sym_5647 δ θ R) := fun a b h => by
  unfold aux_sym_5647
  gcongr

theorem aux_le_lem_530 (a : ℝ) : |aux_sym_5647 δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [aux_sym_5647]
  exact_mod_cast this

theorem aux_lem_8034 (hδ : 0 < δ) : aux_sym_6440.AuxNs1460 (aux_sym_5647 δ θ R) :=
  ⟨aux_lem_24131 hδ, R, fun a => (aux_le_lem_530 a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem aux_lem_13060 (hδ : 0 < δ) : aux_sym_6440.AuxNs1460 fun a => -aux_sym_5647 δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (aux_lem_24131 hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (aux_le_lem_530 _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem eq_of_nnreal_lem_344 {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    aux_sym_6440.comp (aux_sym_5647 δ θ R) (aux_lem_8034 hδ) n = aux_decl_664 R ((δ⁻¹ • n).aux_sym_366 θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ aux_sym_5647 δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ aux_sym_5647 δ θ R b := fun b => by
    rw [aux_sym_5647, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [aux_sym_6440.aux_sym_9987, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, aux_iff_lem_1379 hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem i_sup_eq_lem_51 (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (aux_sym_6440.comp _ (aux_lem_13060 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -aux_sym_5647 δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -aux_sym_5647 δ θ R (-b) ↔ ¬ m ≤ aux_sym_5647 δ θ R (-b) := by
      rw [aux_sym_5647]
      norm_cast
      omega
    rw [lt, aux_iff_lem_1379 hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [aux_sym_6440.aux_sym_9987, Set.mem_ofPred_eq, cut]

end aux_sym_10033.AuxNs3471
end aux_sym_4249
