module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
import Proofs.Matrix.MatrixIdealRingHom3
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Measure.MeasurableMeasureIntegrable148
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureIntegrableIntegralEqZero8
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureIntegralFilterExists2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

theorem aux_eq_lem_15976 {T : aux_sym_4249.aux_sym_223} {X Y : T.Sub Unit} (hX : T.AuxNs94 X) (hY : T.AuxNs94 Y) :
    T.aux_sym_6907 X (T.o ⊔ T.aux_sym_9569 (-1) Y) = T.aux_sym_332 (T.aux_sym_3054 1 X ⊓ T.aux_sym_3054 1 Y) := by
  have h_step_10594 : T.o ∈ T.C Unit := by
    simpa only [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using aux_sym_4249.aux_sym_223.aux_mem_lem_2553 (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have h_step_16762 : Y ∈ T.C Unit := hY.1
  have h_step_51372 : X ≤ T.o := by simpa only [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using hX.2.1
  have h_step_21084 : Y ≤ T.o := by simpa only [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using hY.2.1
  have hpX : T.aux_sym_9569 (-1) X ∈ T.C Unit := T.aux_sym_7336 _ _ hXC
  have aux_sym_4677 : T.aux_sym_9569 (-1) Y ∈ T.C Unit := T.aux_sym_7336 _ _ h_step_16762
  have hn : T.o ⊔ T.aux_sym_9569 (-1) Y ∈ T.L Unit := by
    have h := T.fld_2495 0 _ aux_sym_4677
    rwa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223, aux_sym_4249.aux_sym_223.aux_eq_lem_845 h_step_10594, sup_comm] at h
  have aux_sym_10309 : T.o ⊔ T.aux_sym_9569 (-1) Y ∈ T.C Unit := T.fld_1412 Unit hn
  have aux_sym_10764 : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.aux_sym_9569 (-1) V := fun hV => by
    have h := aux_sym_4249.aux_sym_223.aux_sym_9837 (s := -1) (t := 0) (by norm_num) hV
    rwa [aux_sym_4249.aux_sym_223.aux_eq_lem_845 hV] at h
  have hle : T.o ⊔ T.aux_sym_9569 (-1) Y ≤ T.aux_sym_9569 (-1) T.o :=
    sup_le (aux_sym_10764 h_step_10594) ((aux_sym_4249.aux_sym_223.aux_sym_4375 _ h_step_16762 h_step_10594).2 h_step_21084)
  rw [aux_sym_4249.aux_sym_223.aux_eq_lem_8850 hX hn hle, aux_sym_4249.aux_sym_223.aux_eq_lem_16223, aux_sym_4249.aux_sym_223.aux_sym_204]
  have h_step_27813 : X ≤ (T.o ⊔ T.aux_sym_9569 (-1) Y) ⊓ T.aux_sym_9569 (-1) X := le_inf (h_step_51372.trans le_sup_left) (aux_sym_10764 hXC)
  have h0 : T.rel X ((T.o ⊔ T.aux_sym_9569 (-1) Y) ⊓ T.aux_sym_9569 (-1) X) = 0 := by
    rw [AuxStruct318.aux_eq_lem_146 _ (B' := X) (by rw [inf_eq_left.2 h_step_27813, inf_idem]), AuxStruct318.aux_eq_zero_lem_1373]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.aux_sym_9569 1 (T.aux_sym_9569 (-1) V) = V := fun hV => by
    rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, aux_sym_4249.aux_sym_223.aux_eq_lem_845 hV]
  have hA' : T.aux_sym_9569 1 ((T.o ⊔ T.aux_sym_9569 (-1) Y) ⊓ T.aux_sym_9569 (-1) X) = (T.aux_sym_9569 1 T.o ⊔ Y) ⊓ X := by
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_5686 _ aux_sym_10309 hpX, aux_sym_4249.aux_sym_223.aux_eq_lem_4766 _ h_step_10594 aux_sym_4677, e h_step_16762, e hXC]
  have hpure : X ⊓ T.aux_sym_9569 1 T.o = T.aux_sym_9569 1 X := by
    simpa only [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.aux_sym_9569 (-1) Y) ⊓ T.aux_sym_9569 (-1) X) X =
      T.rel ((T.aux_sym_9569 1 T.o ⊔ Y) ⊓ X) (T.aux_sym_9569 1 T.o) := by
    rw [← aux_sym_4249.aux_sym_223.aux_eq_lem_9031 1 ((T.C Unit).inf_mem aux_sym_10309 hpX) hXC, hA', ← hpure]
    exact AuxStruct318.aux_eq_lem_146 _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.aux_sym_9569 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have h_step_3053 : T.aux_sym_3054 1 X ⊓ T.aux_sym_3054 1 Y = (T.aux_sym_9569 1 T.o ⊔ Y) ⊓ X ⊔ T.aux_sym_9569 1 T.o := by
    simp only [aux_sym_4249.aux_sym_223.aux_sym_3054, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.aux_sym_9569 1 T.o ≤ T.aux_sym_9569 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← AuxStruct318.aux_eq_lem_15046, ← h_step_3053]
  simp only [aux_sym_4249.aux_sym_223.aux_sym_332, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

theorem aux_lem_12850 (Z : aux_sym_5890 B ι R) (S U : M.Sub Unit) :
    B.T.aux_sym_6907 (B.aux_sym_2528 S) (B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U)) = aux_sym_3844.aux_sym_6360 (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← AuxNs281.aux_lem_16743 Z S U]
  exact aux_eq_lem_15976 (B.fld_288 S).1 (B.fld_288 U).1

theorem aux_eq_lem_11874 (U : M.Sub Unit) :
    (B.aux_sym_195.fld_2693 (aux_sym_6440.aux_sym_294 U)).pt.1 = B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U) := by
  have h_step_10594 : B.T.o ∈ B.T.C Unit := by
    simpa only [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using aux_sym_4249.aux_sym_223.aux_mem_lem_2553 (T := B.T) (ι := Unit)
  have h_step_50695 : B.aux_sym_2528 U ∈ B.T.C Unit := (B.fld_288 U).1.1
  have h_step_52022 : B.aux_sym_2528 (⊤ : M.Sub Unit) = B.T.o := B.aux_sym_195.aux_eq_lem_9487
  have h_step_3173 : B.aux_sym_2528 (⊥ : M.Sub Unit) = ⊥ := B.aux_sym_195.aux_eq_lem_7196
  have hfin : (Set.range (aux_sym_6440.aux_sym_294 U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [aux_sym_6440.aux_sym_4019]
    split_ifs <;> simp
  refine (B.aux_sym_195.fld_791 (aux_sym_6440.aux_sym_294 U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.aux_sym_9569 (-β) (B.aux_sym_2528 ((aux_sym_6440.aux_sym_294 U).step β)) ≤ B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U)
    rw [aux_sym_6440.aux_sym_4019]
    split_ifs with h1 h2
    · rw [h_step_52022]
      exact (B.T.aux_sym_2354 (-β) (by linarith) B.T.o h_step_10594).trans le_sup_left
    · exact (aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith : (-1 : ℝ) ≤ -β) h_step_50695).trans le_sup_right
    · rw [h_step_3173, aux_sym_4249.aux_sym_223.aux_eq_lem_13946]
      exact bot_le
  · have h0 : B.T.aux_sym_9569 (-0) (B.aux_sym_2528 ((aux_sym_6440.aux_sym_294 U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, aux_sym_6440.aux_eq_lem_13615 U le_rfl, h_step_52022, aux_sym_4249.aux_sym_223.aux_eq_lem_845 h_step_10594] at h0
  · have h1 : B.T.aux_sym_9569 (-1) (B.aux_sym_2528 ((aux_sym_6440.aux_sym_294 U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [aux_sym_6440.aux_eq_lem_8024] at h1

theorem aux_eq_lem_9598 (Z : aux_sym_5890 B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) = aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (aux_sym_6440.aux_sym_294 (Z.red U)).aux_sym_2728 := by
  have hn := aux_eq_lem_11874 (B := B) U
  have aux_sym_1930 : B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U) ∈ B.T.L Unit := hn ▸ (B.aux_sym_195.fld_2693 (aux_sym_6440.aux_sym_294 U)).pt.2
  have aux_sym_2202 : (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)).pt.1 =
      B.T.aux_sym_9569 (-(-aux_sym_3844.aux_sym_6360 U)) (B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U)) := by
    rw [neg_neg, ← hn, ← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_8348]
    exact B.aux_sym_195.aux_eq_lem_4658 _
  have h0 : B.aux_sym_195.aux_sym_10069 (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) = 0 := (B.aux_sym_195.dist_nnreal_eq_zero_lem (aux_sym_6440.aux_sym_294 U) 0).2.1
  have key : ∀ β : ℝ, B.T.aux_sym_6907 (B.aux_sym_2528 (y.step β))
      (B.T.aux_sym_9569 (-(-aux_sym_3844.aux_sym_6360 U)) (B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U))) =
      (aux_sym_4249.val (Z.red U ⊓ (Z.auxDef_6224 y).step β) - if β ≤ 0 then aux_sym_4249.val (Z.red U) else 0) -
        aux_sym_3844.aux_sym_6360 U * (aux_sym_4249.val (y.step β) - if β ≤ 0 then aux_sym_4249.aux_sym_127 (M.Sub Unit) else 0) := by
    intro β
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_15594 (B.fld_288 _).1 aux_sym_1930, aux_lem_12850 Z, (B.fld_288 _).2, aux_sym_5890.aux_sym_4084]
    simp only [aux_sym_3844.aux_eq_lem_4150, Z.aux_sym_9838, aux_sym_3844.aux_sym_10508, B.aux_sym_1852, inf_comm]
    split_ifs <;> ring
  have h_step_38333 : MeasureTheory.Integrable fun a : ℝ =>
      aux_sym_4249.val (y.step a) - if a ≤ 0 then aux_sym_4249.aux_sym_127 (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, aux_sym_4249.aux_sym_127] using aux_sym_6440.integrable_le_lem_2 (⊤ : M.Sub Unit) y
  rw [B.aux_sym_195.integral_eq_lem_105 y hy _ h0, aux_sym_2202]
  rw [show (fun β => B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 (y.step β))
      (B.T.aux_sym_9569 (-(-aux_sym_3844.aux_sym_6360 U)) (B.T.o ⊔ B.T.aux_sym_9569 (-1) (B.aux_sym_2528 U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (aux_sym_6440.integrable_le_lem_2 _ _) (h_step_38333.const_mul _),
    MeasureTheory.integral_const_mul, aux_sym_6440.aux_eq_lem_6867 (by rw [aux_sym_3844.aux_sym_10508]; exact Z.fld_2877), aux_sym_876, aux_sym_6440.integral_le_lem_47, (Z.aux_eq_lem_3563 y).1,
    aux_sym_6440.aux_eq_lem_8348, ← aux_sym_6440.integral_le_lem_2 y, aux_sym_3844.aux_eq_lem_4150, Z.aux_sym_9838]
  ring

theorem aux_eq_lem_8942 (Z : aux_sym_5890 B ι R) (y : M.F) (U : M.Sub Unit) :
    B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) = aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (aux_sym_6440.aux_sym_294 (Z.red U)).aux_sym_2728 := by
  have h0 : B.aux_sym_195.aux_sym_10069 (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) = 0 := (B.aux_sym_195.dist_nnreal_eq_zero_lem (aux_sym_6440.aux_sym_294 U) 0).2.1
  have hf : Continuous fun y : M.F => B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) AuxNs423.o))
        fun y : M.F => B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.aux_sym_195.dist_nnreal_eq_zero_lem y y').2.2.2.2 (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) AuxNs423.o h0 B.aux_sym_195.aux_eq_zero_lem_1065
      rw [B.aux_sym_195.aux_eq_zero_lem_492, B.aux_sym_195.aux_eq_zero_lem_492, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 (by rw [aux_sym_3844.aux_sym_10508]; exact B.aux_sym_1852) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (aux_sym_6440.aux_sym_294 (Z.red U)).aux_sym_2728 := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.auxDef_6224 y).aux_sym_2728 :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (aux_sym_6440.dist_le_lem_184 (by rw [aux_sym_3844.aux_sym_10508]; exact Z.fld_2877) _ _).trans (Z.dist_le_lem_162 y y')
    exact continuous_lem_125.comp (hr.continuous.prodMk continuous_const)
  have aux_sym_446 : IsClosed {y : M.F | B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) =
      aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (aux_sym_6440.aux_sym_294 (Z.red U)).aux_sym_2728} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) =
      aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (aux_sym_6440.aux_sym_294 (Z.red U)).aux_sym_2728} := fun y hy => aux_eq_lem_9598 Z hy U
  exact aux_sym_446.closure_subset_iff.2 hsub (aux_sym_6440.aux_lem_30340 y)

end aux_sym_10207.AuxNs2966
