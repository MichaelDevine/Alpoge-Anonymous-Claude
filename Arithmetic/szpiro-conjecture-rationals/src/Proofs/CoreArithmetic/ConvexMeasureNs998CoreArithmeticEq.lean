module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs998
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toCoreArithmeticNs170.Sub ι} {n : T.toCoreArithmeticNs170.Sub Unit}

theorem core_arithmetic_eq_zero_lem_164 (X : T.toCoreArithmeticNs170.Sub ι) : T.IsArtinGaloisLtPred2 X X = 0 := sub_self _

theorem core_arithmetic_le_lem_6644 (h : X ≤ Y) : T.IsArtinGaloisLtPred2 X Y = -(T.rel Y X).toReal := by
  rw [IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 h, ENNReal.toReal_zero, zero_sub]

theorem core_arithmetic_ne_lem_10 (h : Y ≤ X) : T.IsArtinGaloisLtPred2 X Y = (T.rel X Y).toReal := by
  rw [IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 h, ENNReal.toReal_zero, sub_zero]

theorem core_arithmetic_ne_lem_190 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.IsArtinGaloisLtPred2 X S ≤ T.IsArtinGaloisLtPred2 Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.convex_measure_le_lem_2076 h S)) (ENNReal.toReal_mono hX (T.convex_measure_le_lem_3936 S h))

theorem core_arithmetic_ne_lem_6 {Z : T.toCoreArithmeticNs170.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.convex_measure_le_lem_2974 X Y Z)

theorem core_arithmetic_ne_of_matrix_lem (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  core_arithmetic_ne_lem_6 (tendsto_ne_lem_8 hX) (T.fin Y hY).2

theorem core_arithmetic_le_lem_4830 : T.o ∈ T.L Unit := CoreArithmeticNs170.Sub.matrix_mem_lem_262 T.o ▸ T.matrix_mem_lem_52 Unit

theorem convex_measure_le_lem_1960 (S : T.toCoreArithmeticNs170.Sub ι) : 0 ≤ T.artinGaloisDef_56 S := ENNReal.toReal_nonneg

theorem core_arithmetic_le_lem_2348 (hS' : T.ConvexMeasureNs26 S') (h : S ≤ S') : T.artinGaloisDef_56 S ≤ T.artinGaloisDef_56 S' :=
  ENNReal.toReal_mono (core_arithmetic_ne_of_matrix_lem hS'.1 (tendsto_mem_lem_8 1 (T.matrix_mem_lem_52 ι))) (T.convex_measure_le_lem_2076 h _)

theorem matrix_le_lem_184 (hS : T.ConvexMeasureNs26 S) : T.IsAbsExistsPred10 S = S :=
  le_antisymm (convex_measure_le_lem_1360 hS.1 hS le_rfl) (tendsto_le_lem_8 hS.1 hS.2.1).2.1

theorem convex_measure_eq_lem_1074 (hS : T.ConvexMeasureNs26 S) {r s : ℝ} (h : r ≤ s) : T.tensorPower r S ⊓ T.tensorPower s (T.o.pow ι) = T.tensorPower s S := by
  have e : s = r + (s - r) := by ring
  rw [e, core_arithmetic_eq_lem_15122 _ _ hS.1, core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_3976, ← convex_measure_eq_lem_2640 r hS.1 (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976), hS.2.2 _ (sub_nonneg.2 h)]

theorem core_arithmetic_eq_lem_15166 (hS : T.ConvexMeasureNs26 S) (r s : ℝ) :
    T.rel (T.tensorPower r S) (T.tensorPower s S) = ENNReal.ofReal ((s - r) * T.artinGaloisDef_56 S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.convex_measure_eq_lem_4098 (sub_nonneg.2 h), ← convex_measure_eq_lem_4098 r hS.1 (T.submodule_lt_lem_10 _ _ hS.1), ← core_arithmetic_eq_lem_15122 _ _ hS.1, ← e]
  · rw [T.convex_measure_eq_zero_lem_766 (convex_measure_le_lem_3892 h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (convex_measure_le_lem_1960 S))]

theorem core_arithmetic_eq_lem_11408 (hS : T.ConvexMeasureNs26 S) (r : ℝ) : T.rel (T.tensorPower r S) S = ENNReal.ofReal (-r * T.artinGaloisDef_56 S) := by
  simpa only [convex_measure_mem_lem_46 hS.1, zero_sub] using core_arithmetic_eq_lem_15166 hS r 0

theorem core_arithmetic_eq_lem_15946 (hS : T.ConvexMeasureNs26 S) (r : ℝ) : T.rel S (T.tensorPower r S) = ENNReal.ofReal (r * T.artinGaloisDef_56 S) := by
  simpa only [convex_measure_mem_lem_46 hS.1, sub_zero] using core_arithmetic_eq_lem_15166 hS 0 r

theorem core_arithmetic_le_lem_6228 (hS : T.ConvexMeasureNs26 S) (φ : ℝ) : T.IsArtinGaloisLtPred2 (T.tensorPower (-φ) S) S = φ * T.artinGaloisDef_56 S := by
  rw [IsArtinGaloisLtPred2, core_arithmetic_eq_lem_11408, core_arithmetic_eq_lem_15946, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem convex_measure_le_lem_3422 {S'' : T.toCoreArithmeticNs170.Sub ι} (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (hS'' : T.ConvexMeasureNs26 S'') (h : S ⊔ S' ≤ S'') :
    T.artinGaloisDef_56 S + T.artinGaloisDef_56 S' ≤ T.artinGaloisDef_56 S'' + T.artinGaloisDef_56 (S ⊓ S') := by
  have e := convex_measure_eq_lem_5210 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [matrix_le_lem_184 hS, matrix_le_lem_184 hS', matrix_le_lem_184 (hS.convex_measure_prop_lem_8 hS')] at e
  linarith [core_arithmetic_le_lem_2348 hS'' (convex_measure_le_lem_1360 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem core_arithmetic_le_of_matrix_lem_18 (t : Matrix κ ι ℤ) {B : T.toCoreArithmeticNs170.Sub κ} (hS : T.ConvexMeasureNs26 S) (hK : T.ConvexMeasureNs26 (S ⊓ tensorLiouvilleDef_10 t ⊥))
    (hB : T.ConvexMeasureNs26 B) (h : S.map t ≤ B) : T.artinGaloisDef_56 S ≤ T.artinGaloisDef_56 (S ⊓ tensorLiouvilleDef_10 t ⊥) + T.artinGaloisDef_56 B := by
  have e := convex_measure_eq_of_matrix_lem_90 t hS.1 hS.2.1
  rw [matrix_le_lem_184 hS, matrix_le_lem_184 hK] at e
  linarith [core_arithmetic_le_lem_2348 hB (convex_measure_le_lem_1360 (T.matrix_mem_fld_2 t S hS.1) hB h)]

theorem core_arithmetic_ne_lem_226 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.tensorPower φ S) (n.pow ι) ≠ ∞ :=
  core_arithmetic_ne_of_matrix_lem (T.submodule_lt_lem_10 φ S hS.1) (convex_measure_mem_lem_88 hn)

theorem core_arithmetic_ne_lem_84 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.tensorPower φ S) (n.pow ι ⊓ T.tensorPower φ S) ≠ ∞ := by
  rw [inf_comm, T.prop_fld_2318]
  exact core_arithmetic_ne_lem_226 hS hn φ

theorem core_arithmetic_ne_lem_144 (hS : T.ConvexMeasureNs26 S) {φ : ℝ} (h : X ≤ T.tensorPower φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.convex_measure_le_lem_2076 h S).trans (core_arithmetic_eq_lem_11408 hS φ).le)

theorem core_arithmetic_ne_lem_224 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.tensorPower φ S) ≠ ∞ :=
  core_arithmetic_ne_lem_6 ((core_arithmetic_eq_lem_15946 hS φ).trans_ne ENNReal.ofReal_ne_top) (core_arithmetic_ne_lem_84 hS hn φ)

theorem core_arithmetic_eq_lem_3046 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S =
    φ * T.artinGaloisDef_56 S - (T.rel (T.tensorPower (-φ) S) (n.pow ι)).toReal := by
  rw [convex_measure_eq_lem_7180 (S' := T.tensorPower (-φ) S) ((T.convex_measure_eq_zero_lem_766 inf_le_right).trans_ne ENNReal.zero_ne_top)
    (core_arithmetic_ne_lem_84 hS hn _) (core_arithmetic_ne_lem_144 hS le_rfl)
    ((core_arithmetic_eq_lem_15946 hS _).trans_ne ENNReal.ofReal_ne_top), core_arithmetic_le_lem_6228 hS, core_arithmetic_le_lem_6644 inf_le_right, inf_comm, T.prop_fld_2318]
  ring

theorem core_arithmetic_le_lem_710 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (convex_measure_mem_lem_88 hn)).1 ?_)
  have e := convex_measure_eq_lem_1074 hS (neg_nonpos.2 h)
  rw [convex_measure_mem_lem_46 convex_measure_le_lem_3976, convex_measure_mem_lem_46 hS.1] at e
  calc T.rel (n.pow ι ⊓ T.tensorPower (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.tensorPower (-φ) S) (n.pow ι ⊓ T.tensorPower (-φ) S ⊓ T.o.pow ι) :=
        T.convex_measure_le_lem_3936 _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.prop_fld_2318 _ _).trans_le (T.convex_measure_le_lem_2076 inf_le_left _)

theorem abs_le_lem_1736 (hS : T.ConvexMeasureNs26 S) {φ ψ : ℝ} (h : n ≤ T.tensorPower (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.tensorPower (-ψ) S = n.pow ι ⊓ T.tensorPower (-φ) S := by
  have hn : n.pow ι ≤ T.tensorPower (-φ) (T.o.pow ι) := by
    rw [convex_measure_eq_lem_7308 _ (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)]
    exact core_arithmetic_le_lem_48 h
  rw [← convex_measure_eq_lem_1074 hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem core_arithmetic_le_lem_3500 {φ : ℝ} (h : T.tensorPower φ T.o ≤ T.tensorPower (-φ) T.o) : 0 ≤ φ := by
  have := (T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 Unit).monotone
    (show (⟨_, tendsto_mem_lem_8 φ core_arithmetic_le_lem_4830⟩ : T.L Unit) ≤ ⟨_, tendsto_mem_lem_8 (-φ) core_arithmetic_le_lem_4830⟩ from h)
  simp only [card_eq_lem_554 _ core_arithmetic_le_lem_4830, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem core_arithmetic_le_lem_6482 (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.tensorPower φ T.o ≤ n) : T.rel (T.tensorPower (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.artinGaloisDef_56 S' - T.artinGaloisDef_56 S)) + T.rel (T.tensorPower (-φ) S) (n.pow ι) := by
  have ho : T.tensorPower φ (T.o.pow ι) ≤ n.pow ι := by
    rw [convex_measure_eq_lem_7308 _ (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)]
    exact core_arithmetic_le_lem_48 hn
  refine (T.convex_measure_le_lem_2974 _ (T.tensorPower (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.matrix_linear_eq_lem_12718 _ _).le)
  have hw := hS'.convex_measure_le_lem_4302 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, coreArithmeticDef_804, ← convex_measure_eq_lem_4098 (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976)),
    convex_measure_eq_lem_2176 _ hS.1 (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976), ← core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_3976, show -φ + 2 * φ = φ by ring] at hw
  exact (T.convex_measure_le_lem_3936 _ (sup_le_sup_left ho _)).trans hw

end PlacedTensorLiouville.ConvexMeasureNs998
