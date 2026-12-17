module
public import Proofs.Measure.MeasurePolySubmodule2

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

theorem aux_lem_24131 (hδ : 0 < δ) : Monotone (aux_sym_5647 δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem aux_le_lem_530 (a : ℝ) : |aux_sym_5647 δ θ R a| ≤ R := by
  rw [aux_sym_5647, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem aux_lem_1077 (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem aux_lem_8034 (hδ : 0 < δ) : aux_sym_6440.AuxNs1460 (aux_sym_5647 δ θ R) :=
  ⟨aux_lem_24131 hδ, R, fun a => (aux_le_lem_530 a).trans (aux_lem_1077 a)⟩

theorem aux_lem_13060 (hδ : 0 < δ) : aux_sym_6440.AuxNs1460 fun a => -aux_sym_5647 δ θ R (-a) :=
  ⟨((aux_lem_24131 hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (aux_le_lem_530 _).trans (aux_lem_1077 a)⟩

theorem eq_of_nnreal_lem_344 {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    aux_sym_6440.comp (aux_sym_5647 δ θ R) (aux_lem_8034 hδ) n = aux_decl_664 R ((δ⁻¹ • n).aux_sym_366 θ) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  have key b : a ≤ aux_sym_5647 δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (aux_iff_lem_1379 hδ))
  simp [aux_sym_6440.aux_sym_9987, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_3903,
    aux_sym_6440.aux_sym_10291 (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem i_sup_eq_lem_51 (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (aux_sym_6440.comp _ (aux_lem_13060 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, aux_sym_5647 δ θ R (-b) = k := ⟨_, rfl⟩
  have h := aux_iff_lem_1379 (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end aux_sym_10033.AuxNs3471
end aux_sym_4249
