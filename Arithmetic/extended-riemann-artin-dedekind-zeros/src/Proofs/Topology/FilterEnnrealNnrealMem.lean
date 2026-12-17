module
public import Proofs.Topology.TendstoNhdsFilter26
import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Convex.ConvexMeasureIntegrable2
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5924

open aux_sym_4249 aux_sym_10207.AuxNs1824

variable {T : aux_sym_223} {ι : Type} [Fintype ι]

namespace FilterEnnrealNs

theorem aux_mem_lem_114 : T.o ∈ T.C Unit := by
  have h := T.fld_1412 Unit (T.aux_sym_2712 Unit)
  rwa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] at h

theorem aux_le_lem_9576 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.aux_sym_388 Λ E) (a : ℝ) :
    T.aux_sym_9569 (a + E) (T.o.pow ι) ≤ T.aux_sym_9569 a (Λ.pow ι) := by
  have h_step_37777 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have h_step_42227 : Λ.pow ι ∈ T.C ι := aux_sym_4249.aux_sym_223.aux_lem_26 hΛ
  rw [aux_sym_4249.aux_sym_223.aux_lem_19528 a E h_step_37777]
  refine (aux_sym_4249.aux_sym_223.aux_sym_4375 a (T.aux_sym_7336 E _ h_step_37777) h_step_42227).mpr ?_
  rw [aux_sym_4249.aux_sym_223.aux_lem_31648 E aux_mem_lem_114]
  exact aux_sym_4249.AuxStruct26.Sub.aux_lem_22845 hb.1

theorem aux_le_lem_3091 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.aux_sym_388 Λ E) (a : ℝ) :
    T.aux_sym_9569 a (Λ.pow ι) ≤ T.aux_sym_9569 (a + -E) (T.o.pow ι) := by
  have h_step_37777 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have h_step_42227 : Λ.pow ι ∈ T.C ι := aux_sym_4249.aux_sym_223.aux_lem_26 hΛ
  rw [aux_sym_4249.aux_sym_223.aux_lem_19528 a (-E) h_step_37777]
  refine (aux_sym_4249.aux_sym_223.aux_sym_4375 a h_step_42227 (T.aux_sym_7336 (-E) _ h_step_37777)).mpr ?_
  rw [aux_sym_4249.aux_sym_223.aux_lem_31648 (-E) aux_mem_lem_114]
  exact aux_sym_4249.AuxStruct26.Sub.aux_lem_22845 hb.2

theorem aux_eq_lem_9312 {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.aux_sym_9569 c A ≤ B) (hfA : T.rel A (T.aux_sym_9569 c A) ≠ ∞) (hfB : T.rel B (T.aux_sym_9569 c B) ≠ ∞) :
    (T.rel B (T.aux_sym_9569 c B)).toReal = (T.rel A (T.aux_sym_9569 c A)).toReal := by
  have h_step_54416 : T.aux_sym_9569 c B ≤ T.aux_sym_9569 c A := (aux_sym_4249.aux_sym_223.aux_sym_4375 c hB hA).mpr hBA
  have h_step_50523 : T.aux_sym_9569 c B ≤ B := T.aux_sym_2354 c hc B hB
  have h_step_590 : T.aux_sym_9569 c A ≤ A := T.aux_sym_2354 c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (AuxNs2399.aux_le_lem_9646 _ A hAB)
  have aux_sym_7014 : T.rel B A = 0 := T.aux_sym_7315 hBA
  have aux_sym_619 : T.rel (T.aux_sym_9569 c B) B = 0 := T.aux_sym_7315 h_step_50523
  have aux_sym_2634 : T.rel (T.aux_sym_9569 c A) A = 0 := T.aux_sym_7315 h_step_590
  have aux_sym_6603 : T.rel (T.aux_sym_9569 c B) (T.aux_sym_9569 c A) = 0 := T.aux_sym_7315 h_step_54416
  have r1 : T.rel (T.aux_sym_9569 c A) (T.aux_sym_9569 c B) = T.rel A B := aux_sym_4249.aux_sym_223.aux_eq_lem_9031 c hA hB
  have e1 := aux_sym_4249.aux_sym_223.aux_eq_lem_15491 (S := A) (S' := B) (U := T.aux_sym_9569 c B) hAB' (by rw [aux_sym_7014]; exact ENNReal.zero_ne_top)
    hfB (by rw [aux_sym_619]; exact ENNReal.zero_ne_top)
  have e2 := aux_sym_4249.aux_sym_223.aux_eq_lem_15491 (S := A) (S' := T.aux_sym_9569 c A) (U := T.aux_sym_9569 c B) hfA
    (by rw [aux_sym_2634]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [aux_sym_6603]; exact ENNReal.zero_ne_top)
  simp only [aux_sym_4249.aux_sym_223.aux_sym_204, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end FilterEnnrealNs

open FilterEnnrealNs

variable {Λ : T.Sub Unit}

theorem aux_eq_lem_5127 (h : AuxNs311 T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.aux_sym_388 Λ E) {S : T.Sub ι}
    (hS : T.AuxNs94 S) :
    (T.aux_sym_4025 Λ h).AuxNs94 (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S) ∧ (T.aux_sym_4025 Λ h).aux_sym_332 (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S) = T.aux_sym_332 S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have h_step_10594 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have h_step_55480 : Λ ∈ T.C Unit := T.fld_1412 Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := aux_sym_4249.aux_sym_223.aux_lem_26 h_step_55480
  have aux_sym_5944 : T.aux_sym_9569 (-E) S ∈ T.C ι := T.aux_sym_7336 (-E) S hSC
  have hX : Λ.pow ι ⊓ T.aux_sym_9569 (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ aux_sym_5944
  have hpure : (T.aux_sym_4025 Λ h).AuxNs94 (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.aux_sym_9569 (-E) S ⊓ T.aux_sym_9569 t (Λ.pow ι) = T.aux_sym_9569 t (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S)
    have key := congrArg (T.aux_sym_9569 (-E)) (hSt t ht)
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_5686 (-E) hSC (T.aux_sym_7336 t _ h_step_10594), ← aux_sym_4249.aux_sym_223.aux_lem_19528 (-E) t h_step_10594,
      ← aux_sym_4249.aux_sym_223.aux_lem_19528 (-E) t hSC, show -E + t = t + -E by ring] at key
    have h_step_12739 : T.aux_sym_9569 t (Λ.pow ι) ≤ Λ.pow ι := T.aux_sym_2354 t ht _ hQ
    have aux_sym_10764 : T.aux_sym_9569 t (Λ.pow ι) ≤ T.aux_sym_9569 (t + -E) (T.o.pow ι) := aux_le_lem_3091 h_step_55480 hb t
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_5686 t hQ aux_sym_5944, ← aux_sym_4249.aux_sym_223.aux_lem_19528 t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans aux_sym_10764))
    · exact le_inf (le_inf (inf_le_left.trans h_step_12739) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with h_step_47321
  have hc : 0 ≤ c := by rw [h_step_47321]; linarith
  have hcpos : 0 < c := by rw [h_step_47321]; linarith
  have h_step_55049 : T.rel (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S) (T.aux_sym_9569 c (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S)) =
      ENNReal.ofReal (c * (T.aux_sym_4025 Λ h).aux_sym_332 (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S)) :=
    aux_sym_4249.aux_sym_223.AuxNs94.aux_eq_lem_9031 hpure hc
  have h_step_34500 : T.rel S (T.aux_sym_9569 c S) = ENNReal.ofReal (c * T.aux_sym_332 S) :=
    aux_sym_4249.aux_sym_223.AuxNs94.aux_eq_lem_9031 ⟨hSC, hSo, hSt⟩ hc
  have h_step_28710 : T.rel (T.aux_sym_9569 (-E) S) (T.aux_sym_9569 c (T.aux_sym_9569 (-E) S)) = T.rel S (T.aux_sym_9569 c S) := by
    rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 c (-E) hSC, add_comm c (-E), aux_sym_4249.aux_sym_223.aux_lem_19528 (-E) c hSC,
      aux_sym_4249.aux_sym_223.aux_eq_lem_9031 (-E) hSC (T.aux_sym_7336 c S hSC)]
  have hsq : T.aux_sym_9569 c (T.aux_sym_9569 (-E) S) ≤ Λ.pow ι ⊓ T.aux_sym_9569 (-E) S := by
    refine le_inf ?_ (T.aux_sym_2354 c hc _ aux_sym_5944)
    rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 c (-E) hSC]
    calc T.aux_sym_9569 (c + -E) S ≤ T.aux_sym_9569 (c + -E) (T.o.pow ι) := (aux_sym_4249.aux_sym_223.aux_sym_4375 _ hSC h_step_10594).mpr hSo
      _ ≤ T.aux_sym_9569 (0 + E) (T.o.pow ι) := aux_sym_4249.aux_sym_223.aux_sym_9837 (by rw [h_step_47321]; linarith) h_step_10594
      _ ≤ T.aux_sym_9569 0 (Λ.pow ι) := aux_le_lem_9576 h_step_55480 hb 0
      _ = Λ.pow ι := aux_sym_4249.aux_sym_223.aux_eq_lem_845 hQ
  have heq := aux_eq_lem_9312 aux_sym_5944 hX hc inf_le_right hsq
    (by rw [h_step_28710, h_step_34500]; exact ENNReal.ofReal_ne_top) (by rw [h_step_55049]; exact ENNReal.ofReal_ne_top)
  rw [h_step_55049, h_step_28710, h_step_34500] at heq
  have h0 : 0 ≤ (T.aux_sym_4025 Λ h).aux_sym_332 (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.aux_sym_332 S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end aux_sym_10207.AuxNs1824.AuxNs5924
