import Proofs.NumberField.NumberFieldPlaceMvpoly38
import Proofs.NumberField.NumberFieldPlaceValuationLe2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.AuxNs108 aux_sym_5167.AuxNs108.AuxNs3317

namespace AuxNs5225
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def matrixDef_89 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem matrix_eq_lem_269 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l = (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem matrix_eq_lem_28 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * matrixDef_89 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => matrixDef_89 i₀ e u k j) i = _
  rw [matrix_eq_lem_269]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [matrixDef_89]
      field_simp
    · simp [matrixDef_89, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [matrixDef_89, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem eq_of_place_lem_13 {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (aux_sym_1189 : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := lt_of_place_lem_19 w
  have aux_sym_10818 : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul aux_sym_10818.ne' (by positivity), Real.log_zpow, log_lem_8 w hy, log_lem_8 w hu, aux_sym_1189] at a₁
  rw [Real.log_div (by positivity) aux_sym_10818.ne', Real.log_zpow, log_lem_8 w hy, log_lem_8 w hu, aux_sym_1189] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem ideal_eq_of_place_lem_6 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (aux_sym_1189 : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have aux_sym_1137 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := log_lem_8 w hu
  rw [aux_sym_1189, Int.cast_one, one_mul, placeIdealLogDef_3, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 aux_sym_1137) h

end AuxNs5225
open AuxNs5225

theorem aux_lem_2395 : AuxNs5225 := by
  intro F ι _ _ _ _ K D W x J u aux_sym_6518 κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, h_step_3829⟩, -, hS, huw, aux_sym_4200, aux_sym_3753⟩ := h₁ w
  have h_step_22970 := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (h_step_3829 hk)
    obtain ⟨aux_sym_1189, hwe⟩ := aux_sym_3753 hk
    have hM := matrix_eq_lem_28 he h_step_22970
    show (matrixDef_245 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [matrixDef_245, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v aux_sym_6589 => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [matrixDef_89, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact aux_le_lem_6103 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t (κ₁ w).i₀ := by
        intro l
        rw [← matrix_eq_lem_269 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, ideal_eq_of_place_lem_6 h_step_22970 aux_sym_1189, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (aux_sym_6589 _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          eq_of_place_lem_13 (hx l) h_step_22970 aux_sym_1189 (aux_sym_4200 l).1 (by simpa [hk] using (aux_sym_4200 l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact aux_sym_6589 l
  · have h1 : matrixDef_245 (κ₁ w) (u false) = 1 := by simp [matrixDef_245, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v aux_sym_6589 => ⟨0, by simp, fun l => by simpa using aux_sym_6589 l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end aux_sym_5167.AuxNs1036
