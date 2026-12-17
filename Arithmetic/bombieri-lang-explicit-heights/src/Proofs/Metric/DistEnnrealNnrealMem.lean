module

public import Proofs.Measure.MeasureIntegralFilterExists
import Proofs.Measure.MeasurableMeasureIntegrableEq8
import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace aux_sym_4249.aux_sym_9762.DistEnnrealNs
open aux_sym_223 aux_sym_223.AuxNs2376
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z z' : aux_sym_6440 𝔏}

theorem aux_sym_5596 (S : 𝔏) : v.aux_sym_2528 S ∈ v.T.C Unit := (v.pure S).1

theorem aux_le_lem_3776 (S : 𝔏) : v.aux_sym_2528 S ≤ v.T.o := aux_eq_lem_16223 v.T.o ▸ (v.pure S).2.1

theorem aux_sym_7501 (z : aux_sym_6440 𝔏) : (v.fld_2693 z).pt.1 ∈ v.T.C Unit := v.T.fld_1412 _ (v.fld_2693 z).pt.2

theorem aux_le_lem_643 (hz : (range z.step).Finite) (c : ℝ) : v.aux_sym_2528 (z.step c) ≤ v.T.aux_sym_9569 c (v.fld_2693 z).pt.1 := by
  have le := (aux_sym_4375 c (v.T.aux_sym_7336 _ _ (aux_sym_5596 v _)) (aux_sym_7501 v z)).2 ((v.fld_791 z hz).1 (mem_range_self c))
  rwa [← aux_lem_19528 _ _ (aux_sym_5596 v _), add_neg_cancel, aux_eq_lem_845 (aux_sym_5596 v _)] at le

theorem aux_le_lem_1704 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.fld_2693 z).pt.1 ≤ v.T.aux_sym_9569 (-M) (v.aux_sym_2528 (z.step c)) ⊔ v.T.aux_sym_9569 (-c) v.T.o := by
  have hs := aux_sym_6440.aux_lem_14077 hz
  obtain ⟨R, -, -, top⟩ := hs.aux_lem_15416
  refine ⟨max M₀ R, le_max_left _ _, (v.fld_791 z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((aux_sym_4375 _ (aux_sym_5596 v _) aux_mem_lem_932).2 (aux_le_lem_3776 v _)).trans
      (aux_sym_9837 (neg_le_neg h₁) aux_mem_lem_932)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((aux_sym_4375 _ (aux_sym_5596 v _) (aux_sym_5596 v _)).2 (v.aux_sym_2528.monotone (hs.anti h₁))).trans
      (aux_sym_9837 (neg_le_neg (h₂.trans (le_max_right _ _))) (aux_sym_5596 v _))).trans le_sup_left
  · rw [top β h₂, v.aux_eq_lem_7196, aux_eq_lem_13946]
    exact bot_le

theorem aux_le_lem_1265 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.aux_sym_9569 c (v.fld_2693 z).pt.1 ≤ v.T.aux_sym_3054 φ (v.aux_sym_2528 (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := aux_le_lem_1704 v hz (c - φ) c
  set S := v.aux_sym_2528 (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := aux_sym_5596 v _
  have ho : v.T.o ∈ v.T.C Unit := aux_mem_lem_932
  have aux_sym_864 := (aux_sym_4375 c (aux_sym_7501 v z) ((v.T.C Unit).sup_mem (v.T.aux_sym_7336 _ _ hS) (v.T.aux_sym_7336 _ _ ho))).2 le
  rw [aux_eq_lem_4766 _ (v.T.aux_sym_7336 _ _ hS) (v.T.aux_sym_7336 _ _ ho), ← aux_lem_19528 _ _ hS, ← aux_lem_19528 _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at aux_sym_864
  have pure := aux_lem_4442 (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, aux_eq_lem_845 ho, aux_eq_lem_845 hS] at pure
  refine (inf_le_inf_left _ aux_sym_864).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.aux_sym_2354 φ hφ _ ho), inf_comm, pure, aux_sym_3054, aux_eq_lem_16223]

theorem dist_le_lem_342 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.aux_sym_2528 (z.step c)) (v.T.aux_sym_3054 φ (v.aux_sym_2528 (z'.step (c - φ))))).toReal ≤ dist (v.fld_2693 z) (v.fld_2693 z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toAuxStruct262.aux_ne_lem_71 (v.fld_2693 z).pt (v.fld_2693 z').pt) ?_) (dist_le_lem_31 _ _)
  calc v.T.rel (v.aux_sym_2528 (z.step c)) (v.T.aux_sym_3054 φ (v.aux_sym_2528 (z'.step (c - φ))))
      ≤ v.T.rel (v.aux_sym_2528 (z.step c)) (v.aux_sym_2528 (z.step c) ⊓ v.T.aux_sym_9569 c (v.fld_2693 z').pt.1) :=
        v.T.aux_le_lem_9646 _ ((inf_le_inf_right _ (aux_le_lem_3776 v _)).trans (aux_le_lem_1265 v hz' c hφ))
    _ = v.T.rel (v.aux_sym_2528 (z.step c)) (v.T.aux_sym_9569 c (v.fld_2693 z').pt.1) := v.T.fld_2898 _ _
    _ ≤ v.T.rel (v.T.aux_sym_9569 c (v.fld_2693 z).pt.1) (v.T.aux_sym_9569 c (v.fld_2693 z').pt.1) := v.T.aux_le_lem_5168 (aux_le_lem_643 v hz c) _
    _ = v.T.rel (v.fld_2693 z).pt.1 (v.fld_2693 z').pt.1 := aux_eq_lem_9031 c (aux_sym_7501 v z) (aux_sym_7501 v z')

end aux_sym_4249.aux_sym_9762.DistEnnrealNs
