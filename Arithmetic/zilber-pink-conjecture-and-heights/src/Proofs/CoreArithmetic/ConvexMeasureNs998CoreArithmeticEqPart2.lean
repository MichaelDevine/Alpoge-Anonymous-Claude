module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs998
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toCoreArithmeticNs170.Sub ι}
    {n : T.toCoreArithmeticNs170.Sub Unit}

theorem core_arithmetic_eq_zero_lem_164 (X : T.toCoreArithmeticNs170.Sub ι) : T.IsArtinGaloisLtPred2 X X = 0 := sub_self _

theorem core_arithmetic_le_lem_6644 (h : X ≤ Y) : T.IsArtinGaloisLtPred2 X Y = -(T.rel Y X).toReal := by
  simp [Closed2.IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 h]

theorem core_arithmetic_ne_lem_10 (h : Y ≤ X) : T.IsArtinGaloisLtPred2 X Y = (T.rel X Y).toReal := by
  simp [Closed2.IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 h]

theorem core_arithmetic_ne_lem_190 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.IsArtinGaloisLtPred2 X S ≤ T.IsArtinGaloisLtPred2 Y S := by
  rw [Closed2.IsArtinGaloisLtPred2, Closed2.IsArtinGaloisLtPred2]
  linarith [ENNReal.toReal_mono hY (T.convex_measure_le_lem_2076 h S),
    ENNReal.toReal_mono hX (T.convex_measure_le_lem_3936 S h)]

theorem core_arithmetic_ne_lem_6 {Z : T.toCoreArithmeticNs170.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.convex_measure_le_lem_2974 X Y Z)

theorem core_arithmetic_ne_of_matrix_lem (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    core_arithmetic_ne_lem_6 (tendsto_ne_lem_8 hX) (T.fin Y hY).2

theorem core_arithmetic_le_lem_4830 : T.o ∈ T.L Unit := by simpa only [Closed2.matrix_mem_lem_262] using T.matrix_mem_lem_52 Unit

theorem convex_measure_le_lem_1960 (S : T.toCoreArithmeticNs170.Sub ι) : 0 ≤ T.artinGaloisDef_56 S := ENNReal.toReal_nonneg

theorem core_arithmetic_le_lem_2348 (hS' : T.ConvexMeasureNs26 S') (h : S ≤ S') : T.artinGaloisDef_56 S ≤ T.artinGaloisDef_56 S' :=
    ENNReal.toReal_mono (core_arithmetic_ne_of_matrix_lem hS'.1 (tendsto_mem_lem_8 1 (T.matrix_mem_lem_52 ι))) (T.convex_measure_le_lem_2076 h _)

theorem matrix_le_lem_184 (hS : T.ConvexMeasureNs26 S) : T.IsAbsExistsPred10 S = S :=
    le_antisymm (convex_measure_le_lem_1360 hS.1 hS le_rfl) (tendsto_le_lem_8 hS.1 hS.2.1).2.1

theorem convex_measure_eq_lem_1074 (hS : T.ConvexMeasureNs26 S) {r s : ℝ} (h : r ≤ s) : T.tensorPower r S ⊓ T.tensorPower s (T.o.pow ι) =
    T.tensorPower s S := by
  rw [show s = r + (s - r) by ring, core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_3976, core_arithmetic_eq_lem_15122 _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), convex_measure_eq_lem_2640 _ hS.1 (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976)]

theorem core_arithmetic_eq_lem_15166 (hS : T.ConvexMeasureNs26 S) (r s : ℝ) :
    T.rel (T.tensorPower r S) (T.tensorPower s S) = ENNReal.ofReal ((s - r) * T.artinGaloisDef_56 S) := by
  rcases le_total r s with h | h
  · have e := Closed2.convex_measure_eq_lem_4098 r hS.1 (T.submodule_lt_lem_10 (s - r) S hS.1)
    rw [← core_arithmetic_eq_lem_15122 _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.convex_measure_eq_lem_4098 (sub_nonneg.2 h)]
  · rw [T.convex_measure_eq_zero_lem_766 (convex_measure_le_lem_3892 h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [convex_measure_le_lem_1960 S]

theorem core_arithmetic_eq_lem_11408 (hS : T.ConvexMeasureNs26 S) (r : ℝ) : T.rel (T.tensorPower r S) S = ENNReal.ofReal (-r * T.artinGaloisDef_56 S) :=
    by
  simpa only [convex_measure_mem_lem_46 hS.1, zero_sub] using core_arithmetic_eq_lem_15166 hS r 0

theorem core_arithmetic_eq_lem_15946 (hS : T.ConvexMeasureNs26 S) (r : ℝ) : T.rel S (T.tensorPower r S) = ENNReal.ofReal (r * T.artinGaloisDef_56 S) :=
    by
  simpa only [convex_measure_mem_lem_46 hS.1, sub_zero] using core_arithmetic_eq_lem_15166 hS 0 r

theorem core_arithmetic_le_lem_6228 (hS : T.ConvexMeasureNs26 S) (φ : ℝ) : T.IsArtinGaloisLtPred2 (T.tensorPower (-φ) S) S = φ * T.artinGaloisDef_56 S := by
  rw [Closed2.IsArtinGaloisLtPred2, core_arithmetic_eq_lem_11408 hS, core_arithmetic_eq_lem_15946 hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem convex_measure_le_lem_3422 {S'' : T.toCoreArithmeticNs170.Sub ι} (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (hS'' : T.ConvexMeasureNs26 S'')
    (h : S ⊔ S' ≤ S'') :
    T.artinGaloisDef_56 S + T.artinGaloisDef_56 S' ≤ T.artinGaloisDef_56 S'' + T.artinGaloisDef_56 (S ⊓ S') := by
  have e := convex_measure_eq_lem_5210 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [matrix_le_lem_184 hS, matrix_le_lem_184 hS', matrix_le_lem_184 (hS.convex_measure_prop_lem_8 hS')] at e
  linarith [core_arithmetic_le_lem_2348 hS'' (convex_measure_le_lem_1360 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem core_arithmetic_le_of_matrix_lem_18 (t : Matrix κ ι ℤ) {B : T.toCoreArithmeticNs170.Sub κ} (hS : T.ConvexMeasureNs26 S)
    (hK : T.ConvexMeasureNs26 (S ⊓ tensorLiouvilleDef_10 t ⊥))
    (hB : T.ConvexMeasureNs26 B) (h : S.map t ≤ B) : T.artinGaloisDef_56 S ≤ T.artinGaloisDef_56 (S ⊓ tensorLiouvilleDef_10 t ⊥) + T.artinGaloisDef_56 B := by
  have e := convex_measure_eq_of_matrix_lem_90 t hS.1 hS.2.1
  rw [matrix_le_lem_184 hS, matrix_le_lem_184 hK] at e
  linarith [core_arithmetic_le_lem_2348 hB (convex_measure_le_lem_1360 (T.matrix_mem_fld_2 t S hS.1) hB h)]

theorem core_arithmetic_ne_lem_226 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.tensorPower φ S) (n.pow ι) ≠
    ∞ := core_arithmetic_ne_of_matrix_lem (T.submodule_lt_lem_10 φ S hS.1) (Closed2.convex_measure_mem_lem_88 hn)

theorem core_arithmetic_ne_lem_84 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.tensorPower φ S) (n.pow ι ⊓ T.tensorPower φ S) ≠ ∞ := by
  rw [inf_comm, T.prop_fld_2318]
  exact core_arithmetic_ne_lem_226 hS hn φ

theorem core_arithmetic_ne_lem_144 (hS : T.ConvexMeasureNs26 S) {φ : ℝ} (h : X ≤ T.tensorPower φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [core_arithmetic_eq_lem_11408 hS]) (T.convex_measure_le_lem_2076 h S)

theorem core_arithmetic_ne_lem_224 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.tensorPower φ S) ≠ ∞ :=
    core_arithmetic_ne_lem_6 (by simp [core_arithmetic_eq_lem_15946 hS]) (core_arithmetic_ne_lem_84 hS hn φ)

theorem core_arithmetic_eq_lem_3046 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S =
    φ * T.artinGaloisDef_56 S - (T.rel (T.tensorPower (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.tensorPower (-φ) S ≤ T.tensorPower (-φ) S := inf_le_right
  rw [convex_measure_eq_lem_7180 ((T.convex_measure_eq_zero_lem_766 hQP).trans_ne ENNReal.zero_ne_top) (core_arithmetic_ne_lem_84 hS hn _)
      (core_arithmetic_ne_lem_144 hS le_rfl) ((core_arithmetic_eq_lem_15946 hS _).trans_ne ENNReal.ofReal_ne_top),
    core_arithmetic_le_lem_6644 hQP, core_arithmetic_le_lem_6228 hS, inf_comm, T.prop_fld_2318]
  ring

theorem core_arithmetic_le_lem_710 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.tensorPower (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [convex_measure_mem_lem_46 convex_measure_le_lem_3976, convex_measure_mem_lem_46 hS.1] using convex_measure_eq_lem_1074 hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.tensorPower (-φ) S) S = T.rel (n.pow ι ⊓ T.tensorPower (-φ) S) (T.o.pow ι) :=
    T.matrix_linear_le_lem_34 (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [Closed2.IsArtinGaloisLtPred2, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (Closed2.convex_measure_mem_lem_88 hn)).1 (T.convex_measure_le_lem_2076 inf_le_left _))

theorem abs_le_lem_1736 (hS : T.ConvexMeasureNs26 S) {φ ψ : ℝ} (h : n ≤ T.tensorPower (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.tensorPower (-ψ) S = n.pow ι ⊓ T.tensorPower (-φ) S := by
  have hn' : n.pow ι ≤ T.tensorPower (-φ) (T.o.pow ι) :=
    (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_48 h).trans_eq (convex_measure_eq_lem_7308 _ (T.prop_fld_1106 Unit core_arithmetic_le_lem_4830)).symm
  rw [← convex_measure_eq_lem_1074 hS (neg_le_neg hψ), inf_comm (T.tensorPower (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem core_arithmetic_le_lem_3500 {φ : ℝ} (h : T.tensorPower φ T.o ≤ T.tensorPower (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := card_eq_zero_lem_52 (T := T) (ι := Unit)
  rw [Closed2.matrix_mem_lem_262] at ho hr
  have e := core_arithmetic_eq_lem_15166 ho φ (-φ)
  rw [T.convex_measure_eq_zero_lem_766 h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem core_arithmetic_le_lem_6482 (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.tensorPower φ T.o ≤ n) : T.rel (T.tensorPower (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.artinGaloisDef_56 S' - T.artinGaloisDef_56 S)) + T.rel (T.tensorPower (-φ) S) (n.pow ι) := by
  have hn' : T.tensorPower φ (T.o.pow ι) ≤ n.pow ι :=
    (convex_measure_eq_lem_7308 _ (T.prop_fld_1106 Unit core_arithmetic_le_lem_4830)).trans_le (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_48 hn)
  refine (T.convex_measure_le_lem_2974 _ (T.tensorPower (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.matrix_linear_eq_lem_12718]
  refine add_le_add_left ((T.convex_measure_le_lem_3936 _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.core_arithmetic_eq_lem_20178 (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    Closed2.convex_measure_eq_lem_4098 _ hS'.1 (T.prop_fld_1106 ι (T.prop_fld_1992 _ S hS.1))]
  simpa only [inf_eq_right.2 h, Closed2.coreArithmeticDef_804] using hS'.convex_measure_le_lem_4302 hS (mul_nonneg zero_le_two hφ)

end PlacedTensorLiouville.ConvexMeasureNs998
