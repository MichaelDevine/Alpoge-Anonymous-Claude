module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.ConvexMeasure.ConvexMeasureNs1714ConvexMeasureBij

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville.MatrixLinearNs370

variable {J : Type} [Fintype J] [DecidableEq J]

def matrixZmodZmodDef_14 {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def zmodMatrixZmodDef (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (matrixZmodZmodDef_14 Z)) j - matrixZmodZmodDef_14 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def IsZmodZmodLePred (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def IsZmodZmodLePred12 (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem zmod_eq_of_matrix_lem_26 (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    matrixZmodZmodDef_14 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (matrixZmodZmodDef_14 Z) - (q : ℤ) • zmodMatrixZmodDef q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (matrixZmodZmodDef_14 Z)) j - matrixZmodZmodDef_14 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [matrixZmodZmodDef_14, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [zmodMatrixZmodDef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem combinatorics_graph_eq_of_zmod_lem_80 (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    matrixZmodZmodDef_14 Z = matrixZmodZmodDef_14 (IsZmodZmodLePred q'' m Z) + (q'' : ℤ) • matrixZmodZmodDef_14 (IsZmodZmodLePred12 q'' m Z) := by
  funext j
  simp only [matrixZmodZmodDef_14, IsZmodZmodLePred, IsZmodZmodLePred12, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have core_arithmetic_eq_lem_15176 := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul core_arithmetic_eq_lem_15176)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem combinatorics_graph_eq_of_zmod_lem_66 (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : towerBound → J → ZMod (q'' * m)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => IsZmodZmodLePred q'' m (Z ω)) fun ω => IsZmodZmodLePred12 q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (IsZmodZmodLePred q'' m z, IsZmodZmodLePred12 q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := combinatorics_graph_eq_of_zmod_lem_80 q'' m z
    have hl' := combinatorics_graph_eq_of_zmod_lem_80 q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [matrixZmodZmodDef_14, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (IsZmodZmodLePred q'' m z, IsZmodZmodLePred12 q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact ConvexMeasureNs1714.convex_measure_prop_of_bij_lem_12 IsConvexMeasureExistsPred82 hbij

theorem combinatorics_graph_eq_of_matrix_sum_lem_2 (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (h_norm_le_hyp_172 : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (IsZmodZmodLePred12 q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (IsZmodZmodLePred12 q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    zmodMatrixZmodDef (q'' * m) g Z j = (g.mulVec (matrixZmodZmodDef_14 (IsZmodZmodLePred12 q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (IsZmodZmodLePred12 q'' m Z) j with h_step_hyp_6264
  set S : ℕ := ∑ k, (g j k).natAbs with h_step_hyp_43226
  set A : ℤ := (g.mulVec (matrixZmodZmodDef_14 (IsZmodZmodLePred q'' m Z))) j with h_step_hyp_60346
  set B : ℤ := (g.mulVec (matrixZmodZmodDef_14 (IsZmodZmodLePred12 q'' m Z))) j with h_step_hyp_21066
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [h_step_hyp_6264, h_step_hyp_21066, Matrix.mulVec, dotProduct, matrixZmodZmodDef_14, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [h_step_hyp_43226]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((IsZmodZmodLePred q'' m Z k).val : ℤ)| := by
          simp only [h_step_hyp_60346, Matrix.mulVec, dotProduct, matrixZmodZmodDef_14]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (IsZmodZmodLePred q'' m Z k).val_lt
          have h1 : |((IsZmodZmodLePred q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have h_step_hyp_61312 : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast h_step_hyp_61312.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast h_step_hyp_61312.2
  have hL : g.mulVec (matrixZmodZmodDef_14 Z) j = A + (q'' : ℤ) * B := by
    rw [combinatorics_graph_eq_of_zmod_lem_80 q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [h_step_hyp_60346, h_step_hyp_21066]
  have hc := congrFun (zmod_eq_of_matrix_lem_26 (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have h_step_hyp_14068 : (0 : ℤ) ≤ matrixZmodZmodDef_14 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [matrixZmodZmodDef_14]
    exact Int.natCast_nonneg _
  have hR1 : matrixZmodZmodDef_14 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [matrixZmodZmodDef_14]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have h_step_hyp_55576 : zmodMatrixZmodDef (q'' * m) g Z j = g.mulVec (matrixZmodZmodDef_14 Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := zmodMatrixZmodDef (q'' * m) g Z j
    have linear_recurrence_eq_lem_486 : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (matrixZmodZmodDef_14 Z) j := by linarith
    have linear_recurrence_eq_lem_500 : g.mulVec (matrixZmodZmodDef_14 Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr linear_recurrence_eq_lem_486
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr linear_recurrence_eq_lem_500
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [h_step_hyp_55576, hL]
  push_cast
  exact ConvexMeasureNs1714.convex_measure_eq_of_abs_lem_24 hq hm hA h1 h2

theorem card_zmod_ne_of_matrix_abs_lem (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : towerBound → J → ZMod (q'' * m)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      card_abs_prod_le_lem (fun ω => zmodMatrixZmodDef (q'' * m) g (Z ω) ≠ c (IsZmodZmodLePred12 q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set artinGaloisDef_1108 := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let schemes_curves_prop_lem_1272 : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (matrixZmodZmodDef_14 h)) j / (m : ℤ), ?_⟩
  have hY : MatrixLinearNs1134 (fun ω => artinGaloisDef_1108.mulVec (IsZmodZmodLePred12 q'' m (Z ω))) :=
    ConvexMeasureNs1714.convex_measure_prop_of_bij_lem_12 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (combinatorics_graph_eq_of_zmod_lem_66 q'' m IsConvexMeasureExistsPred82))
      (ConvexMeasureNs1714.bij_zmod_prop_of_matrix_lem q'' m g hg)
  have key : ∀ ω, zmodMatrixZmodDef (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (matrixZmodZmodDef_14 (IsZmodZmodLePred12 q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, artinGaloisDef_1108.mulVec (IsZmodZmodLePred12 q'' m (Z ω)) j ∈ schemes_curves_prop_lem_1272 j := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply coeff_ne_zero_of_val_lem
    funext j
    have := core_arithmetic_eq_lem_7230 j
    simp only [schemes_curves_prop_lem_1272, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact combinatorics_graph_eq_of_matrix_sum_lem_2 q'' m g (Z ω) j this
  have hcard : ∀ j, ((schemes_curves_prop_lem_1272 j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (schemes_curves_prop_lem_1272 j).card ≤ 2 * S j := ConvexMeasureNs1714.card_zmod_le_lem_48 m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((schemes_curves_prop_lem_1272 j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc card_abs_prod_le_lem (fun ω => zmodMatrixZmodDef (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (matrixZmodZmodDef_14 h)) j / (m : ℤ)) (IsZmodZmodLePred12 q'' m (Z ω)))
      ≤ card_abs_prod_le_lem (fun ω => ∃ j, artinGaloisDef_1108.mulVec (IsZmodZmodLePred12 q'' m (Z ω)) j ∈ schemes_curves_prop_lem_1272 j) := ConvexMeasureNs1714.prime_zmod_le_lem_10 key
    _ ≤ ∑ j, card_abs_prod_le_lem (fun ω => artinGaloisDef_1108.mulVec (IsZmodZmodLePred12 q'' m (Z ω)) j ∈ schemes_curves_prop_lem_1272 j) := ConvexMeasureNs1714.sum_exists_lem_126 _
    _ = ∑ j, ((schemes_curves_prop_lem_1272 j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ConvexMeasureNs1714.card_mem_lem_14 (ConvexMeasureNs1714.convex_measure_eq_lem_5760 hY j) (schemes_curves_prop_lem_1272 j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinDedekindLSeries.ArtinGaloisNs38
