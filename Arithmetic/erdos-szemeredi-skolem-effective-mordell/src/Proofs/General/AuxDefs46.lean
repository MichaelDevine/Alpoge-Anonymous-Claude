import Proofs.General.ExpLe2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler18
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler20
import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly73
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq28
import Proofs.General.AuxLemmas992
import Proofs.NumberField.NumberFieldPolyTrace2
import Proofs.General.AuxLemmas968
import Proofs.General.AuxLemmas117

namespace aux_sym_5167.AuxNs500
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs3019 AuxNs3019.AuxNs6255 AuxNs3019.aux_sym_2892

structure AuxNs4497 (A B C : ℕ → ℕ) : Prop where
  fld_1075 : Integral.numberFieldFinrankDef_12 A
  degree : numberFieldFinrankDef_15 B
  aux_sym_3472 : numberFieldPolyFinrankDef_11 B
  aux_sym_3758 : Integral.numberFieldPolyFinrankDef_9 C
  line : AuxNs2440.AuxNs6350 (C 0)
  aux_sym_2811 : AuxNs2440.AuxNs3486 (C 0)
  aux_sym_5250 : AuxNs4487.euclideanDef_8 (C 0)

theorem aux_lem_1434 {G A B C : ℕ → ℕ} (h : aux_sym_8606 G) (frames : numberFieldPlaceMvpolyDef_14 G G) (hA : AuxNs156 1 (aux_sym_1727^[1] G) A)
    (hB : AuxNs156 5 (aux_sym_1727^[1] G) B) (hC : AuxNs156 (0 + 1) (aux_sym_1727^[6] G) C) : AuxNs4497 A B C := by
  have integral : Integral.auxDef_8742 := Integral.of_trace_lem_4 aux_lem_16940
    (aux_lem_27956 aux_lem_5960 aux_decl_175) (aux_lem_28119 aux_decl_175) aux_decl_175
  have up : ∀ i k n, k + i ≤ n → AuxNs156 k (aux_sym_1727^[i] G) (aux_sym_1727^[n] G) := fun i k n hn => ⟨h.aux_sym_9103 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.aux_sym_4452 (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → auxDef_8823 (aux_sym_1727^[n] G) := fun n hn =>
    (aux_lem_28149 (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (AuxNs6255.aux_lem_22870 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (AuxNs6255.aux_lem_22870 _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := AuxNs4487.aux_lem_31807 _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    AuxNs4487.aux_lem_30662 hC.lift f₆ c₆.1 c₆.2⟩

theorem aux_sym_9519 : AuxNs4497 (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  aux_lem_1434 aux_lem_33254 V.AuxNs1303.aux_lem_10243.1 (aux_lem_18487 aux_lem_33254 aux_le_lem_9721 1 1 rfl)
    (aux_lem_18487 aux_lem_33254 aux_le_lem_9721 5 1 rfl) (aux_lem_18487 aux_lem_33254 aux_le_lem_9721 (0 + 1) 6 rfl)

theorem aux_lem_18481 : numberFieldFinrankDef_15 fun g => ack 11 (g + 5) := aux_sym_9519.degree

theorem aux_lem_12664 : numberFieldPolyFinrankDef_11 fun g => ack 11 (g + 5) := aux_sym_9519.aux_sym_3472

theorem aux_lem_26806 : Integral.numberFieldFinrankDef_12 fun g => ack 7 (g + 5) := aux_sym_9519.fld_1075

theorem aux_lem_14108 : Integral.numberFieldPolyFinrankDef_9 fun g => ack 12 (g + 5) := aux_sym_9519.aux_sym_3758

theorem aux_lem_18952 : AuxNs2440.AuxNs6350 (ack 12 5) := by
  have h := aux_sym_9519.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem aux_lem_16112 : AuxNs2440.AuxNs3486 (ack 12 5) := by
  have h := aux_sym_9519.aux_sym_2811
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem aux_lem_7403 : AuxNs4487.euclideanDef_8 (ack 12 5) := by
  have h := aux_sym_9519.aux_sym_5250
  beta_reduce at h
  rwa [Nat.zero_add] at h

end aux_sym_5167.AuxNs500
