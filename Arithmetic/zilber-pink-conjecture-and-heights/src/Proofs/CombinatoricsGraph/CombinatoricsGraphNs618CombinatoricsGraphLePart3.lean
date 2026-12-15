module

public import Proofs.ConvexMeasure.CoreArithmeticNs2728SumExists126
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CombinatoricsGraphAbs

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CoreArithmeticNs2728
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem combinatorics_graph_le_lem_1758 (P Q : towerBound → Prop) : card_abs_prod_le_lem (fun ω => P ω ∨ Q ω) ≤ card_abs_prod_le_lem P + card_abs_prod_le_lem Q := by
  have h := sum_exists_lem_126 (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem combinatorics_graph_eq_lem_5492 {n : ℕ} [NeZero n] {E : towerBound → convexMeasureDef_696 D n} (hE : MatrixLinearNs1134 E) (j : D) :
    MatrixLinearNs1134 (fun ω => E ω j) :=
  MatrixLinearNs1134.comp hE (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem zmod_eq_lem_128 (b : Module.Basis D ℤ O) {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148] {z : ZMod q}
    {u : ZMod val_fld_1148} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < val_fld_1148)
    (h3 : z.val + val_fld_1148 < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod val_fld_1148)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have det_eq_lem_132 : s ≤ (B : ℤ) := by omega
  have combinatoricsGraphDef_120 : u - (s : ZMod val_fld_1148) = (((u.val : ℤ) - s : ℤ) : ZMod val_fld_1148) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have zmodDef_180 : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have h_mem_hyp_3974 : ((val_fld_1148 : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos val_fld_1148
  rw [combinatoricsGraphDef_120, zmodDef_180, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem card_ne_lem_38 (b : Module.Basis D ℤ O) {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148]
    {Z X : towerBound → convexMeasureDef_696 D q} {U : towerBound → convexMeasureDef_696 D val_fld_1148} {t : towerBound → O} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hU : MatrixLinearNs1134 U)
    (hX : ∀ ω, X ω = Z ω + zmodDef_370 b q (core_arithmetic_iff_lem_206 b (U ω)) - zmodDef_370 b q (t ω)) {B : ℕ}
    (hB : ∀ ω, coreArithmeticDef_548 b (t ω) ≤ B) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (X ω) ≠ core_arithmetic_iff_lem_206 b (Z ω) + core_arithmetic_iff_lem_206 b (U ω - zmodDef_370 b val_fld_1148 (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / val_fld_1148 + (val_fld_1148 : ℝ) / q) := by
  classical
  set A : D → towerBound → Prop := fun j ω =>
    (U ω j).val < B ∨ (val_fld_1148 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + val_fld_1148) with hA
  have hsub : ∀ ω, core_arithmetic_iff_lem_206 b (X ω) ≠ core_arithmetic_iff_lem_206 b (Z ω) + core_arithmetic_iff_lem_206 b (U ω - zmodDef_370 b val_fld_1148 (t ω)) → ∃ j, A j ω := by
    intro ω h_step_hyp_23802
    by_contra hc
    push_neg at hc
    apply h_step_hyp_23802
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, coreArithmeticDef_2204⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < val_fld_1148 ∧ (Z ω j).val + val_fld_1148 < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, artin_galois_eq_lem_6138 b, artin_galois_eq_lem_6138 b, artin_galois_eq_lem_6138 b, hX ω]
    have key := zmod_eq_lem_128 b (z := Z ω j) hs g1 g2 coreArithmeticDef_2204
    simpa [zmodDef_370, artin_galois_eq_lem_6138 b, Pi.sub_apply, Pi.add_apply] using key
  have h_step_hyp_46074 : ∀ j, card_abs_prod_le_lem (A j) ≤ 2 * (B : ℝ) / val_fld_1148 + (val_fld_1148 : ℝ) / q := by
    intro j
    have a1 := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_30 (combinatorics_graph_eq_lem_5492 hU j) B
    have a2 := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_14 (combinatorics_graph_eq_lem_5492 hU j) B
    have a3 := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_14 (combinatorics_graph_eq_lem_5492 IsConvexMeasureExistsPred82 j) val_fld_1148
    have matrix_linear_le_lem_2040 := combinatorics_graph_le_lem_1758 (fun ω => (U ω j).val < B) (fun ω => val_fld_1148 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + val_fld_1148)
    have polynomial_rings_le_lem_1078 := combinatorics_graph_le_lem_1758 (fun ω => val_fld_1148 ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + val_fld_1148)
    have e : (2 * (B : ℝ) / val_fld_1148) = (B : ℝ) / val_fld_1148 + (B : ℝ) / val_fld_1148 := by ring
    rw [e]
    exact matrix_linear_le_lem_2040.trans (by linarith)
  calc card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (X ω) ≠ core_arithmetic_iff_lem_206 b (Z ω) + core_arithmetic_iff_lem_206 b (U ω - zmodDef_370 b val_fld_1148 (t ω)))
      ≤ card_abs_prod_le_lem (fun ω => ∃ j, A j ω) := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 hsub
    _ ≤ ∑ j, card_abs_prod_le_lem (A j) := sum_exists_lem_126 A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / val_fld_1148 + (val_fld_1148 : ℝ) / q) := Finset.sum_le_sum fun j _ => h_step_hyp_46074 j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / val_fld_1148 + (val_fld_1148 : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AnalyticZeroFree.Field.CoreArithmeticNs2728
