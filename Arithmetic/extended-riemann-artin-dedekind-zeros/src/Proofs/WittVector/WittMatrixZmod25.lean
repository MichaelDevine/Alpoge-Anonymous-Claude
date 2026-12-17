module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.WittVector.WittCoeff2
public import Proofs.ZMod.ZmodPrimeNnreal31
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureZmodPrime96

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs5759

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section h_step_22916
variable [Fact p.Prime]

def aux_decl_358 (α γ : σ) (y : AuxNs265 p) : Matrix σ σ (AuxNs265 p) := 1 + Matrix.single α γ y

theorem aux_lem_25748 [Fintype σ] {α γ : σ} (aux_sym_8036 : α ≠ γ) (x y : AuxNs265 p) : aux_decl_358 α γ x * aux_decl_358 α γ y = aux_decl_358 α γ (x + y) := by
  simp only [aux_decl_358, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ aux_sym_8036.symm, add_zero,
    Matrix.single_add]
  abel

theorem aux_lem_19874 [Fintype σ] {α γ : σ} (aux_sym_8036 : α ≠ γ) (y : AuxNs265 p) : IsUnit (aux_decl_358 α γ y) :=
  IsUnit.of_mul_eq_one (aux_decl_358 α γ (-y)) (by rw [aux_lem_25748 aux_sym_8036, add_neg_cancel, aux_decl_358, Matrix.single_zero, add_zero])

theorem of_matrix_lem_286 [Fintype σ] {w : Matrix σ σ (AuxNs265 p)} (h : IsUnit w) : AuxNs564 w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold AuxNs564
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_lem_20 {α γ : σ} (aux_sym_8036 : α ≠ γ) (y : AuxNs265 p) :
    (1 : Matrix σ σ (AuxNs265 p)).updateRow α (Pi.single α (1 : AuxNs265 p) + y • (Pi.single γ (1 : AuxNs265 p) : σ → AuxNs265 p)) =
      aux_decl_358 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [aux_decl_358, Matrix.updateRow_apply, aux_sym_8036.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [aux_decl_358, Matrix.updateRow_apply, hc, Matrix.one_apply_ne aux_sym_8036]
      · simp [aux_decl_358, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [aux_decl_358, Matrix.updateRow_apply, hr, Ne.symm hr]


def matrixDef_91 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem aux_eq_lem_5821 (α γ : σ) (c : ℤ) :
    (matrixDef_91 α γ c).map (Int.cast : ℤ → AuxNs265 p) = aux_decl_358 α γ (c : AuxNs265 p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixDef_91, aux_decl_358, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem zmod_sum_lem [Fintype σ] {n : ℕ} (E : σ → aux_sym_1797 → ZMod (p ^ n)) {α γ : σ} (aux_sym_8036 : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixDef_91 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixDef_91, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixDef_91, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem le_of_nnreal_lem_55 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : aux_sym_5807 b l' ≤ aux_sym_5807 b l := by
  unfold aux_sym_5807
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def auxDef_226 (γ : σ) (s : AuxNs265 p) (w : Matrix σ σ (AuxNs265 p)) : Matrix σ σ (AuxNs265 p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem of_matrix_lem_117 [Fintype σ] (γ : σ) {s : AuxNs265 p} (hs : IsUnit s) {w : Matrix σ σ (AuxNs265 p)} (hw : IsUnit w) :
    IsUnit (auxDef_226 γ s w) := by
  have e : auxDef_226 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [auxDef_226, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem witt_lem_7 {α γ : σ} (aux_sym_8036 : α ≠ γ) (t : (aux_sym_1256.aux_sym_7932 p)ˣ) (z : AuxNs265 p) :
    aux_sym_4969 γ t (auxDef_226 γ (WittVector.teichmuller p ((t⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p)) (aux_decl_358 α γ z)) =
      aux_decl_358 α γ (z * WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)) := by
  have ht : WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p) * WittVector.teichmuller p ((t⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, aux_sym_8036,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases h_step_26456 : r = α
      · subst h_step_26456; simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hr, mul_comm]
      · simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hr, Ne.symm h_step_26456, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem witt_matrix_lem_7 (γ : σ) (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    aux_sym_4969 γ t (1 : Matrix σ σ (AuxNs265 p)) = auxDef_226 γ (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [aux_sym_4969, auxDef_226]
    · simp [aux_sym_4969, auxDef_226, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [aux_sym_4969, auxDef_226, hc]
    · simp [aux_sym_4969, auxDef_226, hc, Matrix.one_apply_ne hr]

end h_step_22916

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}

theorem eq_of_matrix_zmod_lem_49 (hU : zmodDef_271 ξ) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : AuxNs265 p}
    (hs : IsUnit s) {w : Matrix σ σ (AuxNs265 p)} (hE : AuxNs2909 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (auxDef_226 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (of_matrix_lem_286 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem zmod_le_of_nnreal_lem_4 (lim : AuxNs3848) (hξ : MatrixZmodSumStruct ζ ξ) (hU : zmodDef_271 ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (aux_sym_8036 : α ≠ γ) (i : ℕ) (h_step_21305 : ∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → aux_sym_1797 → ZMod (p ^ n)) (χ : AuxNs265 p), (AuxNs2909 fun ω β => E β ω) →
      ξ E (aux_decl_358 α γ ((p : AuxNs265 p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (of_matrix_lem_286 (aux_lem_19874 aux_sym_8036 _)) ?_, hξ.base E a hE]
    intro r c
    have e : aux_decl_358 α γ ((p : AuxNs265 p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (AuxNs265 p)) r c =
        Matrix.single α γ ((p : AuxNs265 p) ^ (i + j) * χ) r c := by
      simp [aux_decl_358]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := aux_lem_11227 p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : AuxNs265 p) ^ (i + j) * χ = (p : AuxNs265 p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (aux_sym_1256.aux_sym_7932 p)ˣ := Units.mk0 (t 0) h0
    set s : AuxNs265 p := WittVector.teichmuller p ((u⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p)
    have aux_sym_1270 : WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact aux_sym_1270)
    set z : AuxNs265 p := (p : AuxNs265 p) ^ (i + j) + (p : AuxNs265 p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p) = (p : AuxNs265 p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := aux_sym_1270
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : AuxNs265 p) ^ (i + (j + 1)) * χ') * hts'
    have hF := zmod_sum_lem (p := p) E aux_sym_8036 (i + j)
    have h_step_42058 : AuxNs2909 fun ω β => ∑ δ, ((matrixDef_91 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixDef_91 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert AuxNs4032.aux_lem_15142 hE aux_sym_8036 isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have h_step_38568 : ∀ m, aux_sym_5807 (fun l => a (α, l)) (m + (i + j)) ≤ aux_sym_5807 (fun l => a (γ, l)) m := fun m =>
      (le_of_nnreal_lem_55 _ (by omega)).trans (h_step_21305 m)
    have hmid : ξ E (aux_decl_358 α γ z) a = ζ E a := by
      have e : aux_decl_358 α γ z = aux_decl_358 α γ ((p : AuxNs265 p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixDef_91 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → AuxNs265 p) := by
        have hz' : (p : AuxNs265 p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : AuxNs265 p) = z := by
          simp only [z]; push_cast; ring
        rw [aux_eq_lem_5821, aux_lem_25748 aux_sym_8036, hz']
      rw [e, ← hξ.pull E _ _ a hE h_step_42058 (of_matrix_lem_286 (aux_lem_19874 aux_sym_8036 _)),
        ih (j + 1) (by omega) _ (χ' * s) h_step_42058, hF, hξ.aux_sym_4519 E a α γ (i + j) 1 aux_sym_8036 hE h_step_38568]
    obtain ⟨N, -, hN⟩ := hξ.aux_sym_2624 E γ hE
    have hA := hN (auxDef_226 γ s (aux_decl_358 α γ z)) a u (of_matrix_lem_286 (of_matrix_lem_117 γ hs (aux_lem_19874 aux_sym_8036 z)))
    beta_reduce at hA
    rw [witt_lem_7 aux_sym_8036, hz, eq_of_matrix_zmod_lem_49 hU E a γ hs hE (aux_lem_19874 aux_sym_8036 z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (AuxNs265 p)) a u (of_matrix_lem_286 isUnit_one)
    beta_reduce at hB
    rw [witt_matrix_lem_7, eq_of_matrix_zmod_lem_49 hU E a γ (IsUnit.of_mul_eq_one _ aux_sym_1270) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end AuxNs5759

open AuxNs5759 in
theorem aux_lem_33285 : AuxNs5759 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ aux_sym_8036 hE h_step_21305
  rw [matrix_lem_20 aux_sym_8036]
  simpa using zmod_le_of_nnreal_lem_4 lim hξ hU a aux_sym_8036 i h_step_21305 n 0 (by omega) E χ hE


end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
