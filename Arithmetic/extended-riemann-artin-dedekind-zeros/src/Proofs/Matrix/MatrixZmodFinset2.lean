module

public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureMatrixRingHom3

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249.aux_sym_1256

variable {J : Type} [Fintype J] [DecidableEq J]

def aux_decl_938 {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def matrixZmodDef_2 (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (aux_decl_938 Z)) j - aux_decl_938 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def zmodDef_18 (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def zmodDef_133 (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem matrix_zmod_eq_lem_23 (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    aux_decl_938 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (aux_decl_938 Z) - (q : ℤ) • matrixZmodDef_2 q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (aux_decl_938 Z)) j - aux_decl_938 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [aux_decl_938, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [matrixZmodDef_2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem eq_of_zmod_lem_180 (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    aux_decl_938 Z = aux_decl_938 (zmodDef_18 q'' m Z) + (q'' : ℤ) • aux_decl_938 (zmodDef_133 q'' m Z) := by
  funext j
  simp only [aux_decl_938, zmodDef_18, zmodDef_133, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have aux_sym_6589 := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul aux_sym_6589)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem of_zmod_lem_101 (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : aux_sym_1797 → J → ZMod (q'' * m)} (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 (aux_sym_352 (fun ω => zmodDef_18 q'' m (Z ω)) fun ω => zmodDef_133 q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (zmodDef_18 q'' m z, zmodDef_133 q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := eq_of_zmod_lem_180 q'' m z
    have hl' := eq_of_zmod_lem_180 q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [aux_decl_938, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (zmodDef_18 q'' m z, zmodDef_133 q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact MeasureMatrixNs41.aux_lem_15097 aux_sym_5944 hbij

theorem matrix_eq_of_zmod_sum_lem (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (h_step_54295 : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (zmodDef_133 q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (zmodDef_133 q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    matrixZmodDef_2 (q'' * m) g Z j = (g.mulVec (aux_decl_938 (zmodDef_133 q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (zmodDef_133 q'' m Z) j with h_step_5469
  set S : ℕ := ∑ k, (g j k).natAbs with h_step_38171
  set A : ℤ := (g.mulVec (aux_decl_938 (zmodDef_18 q'' m Z))) j with h_step_53407
  set B : ℤ := (g.mulVec (aux_decl_938 (zmodDef_133 q'' m Z))) j with h_step_18648
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [h_step_5469, h_step_18648, Matrix.mulVec, dotProduct, aux_decl_938, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [h_step_38171]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((zmodDef_18 q'' m Z k).val : ℤ)| := by
          simp only [h_step_53407, Matrix.mulVec, dotProduct, aux_decl_938]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (zmodDef_18 q'' m Z k).val_lt
          have h1 : |((zmodDef_18 q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have h_step_54248 : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast h_step_54248.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast h_step_54248.2
  have hL : g.mulVec (aux_decl_938 Z) j = A + (q'' : ℤ) * B := by
    rw [eq_of_zmod_lem_180 q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [h_step_53407, h_step_18648]
  have hc := congrFun (matrix_zmod_eq_lem_23 (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have h_step_12408 : (0 : ℤ) ≤ aux_decl_938 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [aux_decl_938]
    exact Int.natCast_nonneg _
  have hR1 : aux_decl_938 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [aux_decl_938]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have h_step_49203 : matrixZmodDef_2 (q'' * m) g Z j = g.mulVec (aux_decl_938 Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := matrixZmodDef_2 (q'' * m) g Z j
    have aux_sym_5336 : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (aux_decl_938 Z) j := by linarith
    have aux_sym_5555 : g.mulVec (aux_decl_938 Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr aux_sym_5336
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr aux_sym_5555
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [h_step_49203, hL]
  push_cast
  exact MeasureMatrixNs41.aux_eq_lem_16082 hq hm hA h1 h2

theorem zmod_card_le_of_matrix_lem (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : aux_sym_1797 → J → ZMod (q'' * m)} (aux_sym_5944 : AuxNs2909 Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      aux_sym_297 (fun ω => matrixZmodDef_2 (q'' * m) g (Z ω) ≠ c (zmodDef_133 q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set aux_sym_7426 := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let aux_sym_8494 : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (aux_decl_938 h)) j / (m : ℤ), ?_⟩
  have hY : AuxNs2909 (fun ω => aux_sym_7426.mulVec (zmodDef_133 q'' m (Z ω))) :=
    MeasureMatrixNs41.aux_lem_15097 (aux_sym_1069.aux_sym_10511 (of_zmod_lem_101 q'' m aux_sym_5944))
      (MeasureMatrixNs41.matrix_zmod_bijective_lem q'' m g hg)
  have key : ∀ ω, matrixZmodDef_2 (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (aux_decl_938 (zmodDef_133 q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, aux_sym_7426.mulVec (zmodDef_133 q'' m (Z ω)) j ∈ aux_sym_8494 j := by
    intro ω aux_sym_8036
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    apply aux_sym_8036
    funext j
    have := aux_sym_3246 j
    simp only [aux_sym_8494, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact matrix_eq_of_zmod_sum_lem q'' m g (Z ω) j this
  have hcard : ∀ j, ((aux_sym_8494 j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (aux_sym_8494 j).card ≤ 2 * S j := MeasureMatrixNs41.zmod_finset_le_lem_26 m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((aux_sym_8494 j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc aux_sym_297 (fun ω => matrixZmodDef_2 (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (aux_decl_938 h)) j / (m : ℤ)) (zmodDef_133 q'' m (Z ω)))
      ≤ aux_sym_297 (fun ω => ∃ j, aux_sym_7426.mulVec (zmodDef_133 q'' m (Z ω)) j ∈ aux_sym_8494 j) := MeasureMatrixNs41.aux_le_lem_6681 key
    _ ≤ ∑ j, aux_sym_297 (fun ω => aux_sym_7426.mulVec (zmodDef_133 q'' m (Z ω)) j ∈ aux_sym_8494 j) := MeasureMatrixNs41.sum_le_lem_174 _
    _ = ∑ j, ((aux_sym_8494 j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureMatrixNs41.card_eq_of_finset_lem_3 (MeasureMatrixNs41.aux_lem_25377 hY j) (aux_sym_8494 j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end aux_sym_10207.AuxNs214
