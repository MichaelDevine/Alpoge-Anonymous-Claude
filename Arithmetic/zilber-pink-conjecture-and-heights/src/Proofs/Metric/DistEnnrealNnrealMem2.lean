module

public import Proofs.Measure.MeasureIntegralFilterExists2
import Proofs.Measure.MeasurableMeasureIntegrableEq39
import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace aux_sym_4249.aux_sym_9762.DistEnnrealNs
open aux_sym_223 aux_sym_223.AuxNs2376
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z z' : aux_sym_6440 𝔏}

theorem aux_sym_5596 (S : 𝔏) : v.aux_sym_2528 S ∈ v.T.C Unit := (v.pure S).1

theorem aux_le_lem_3776 (S : 𝔏) : v.aux_sym_2528 S ≤ v.T.o := by simpa only [aux_sym_223.aux_eq_lem_16223] using (v.pure S).2.1

theorem aux_sym_7501 (z : aux_sym_6440 𝔏) : (v.fld_2693 z).pt.1 ∈ v.T.C Unit := v.T.fld_1412 Unit (v.fld_2693 z).pt.2

theorem aux_le_lem_643 (hz : (range z.step).Finite) (c : ℝ) :
    v.aux_sym_2528 (z.step c) ≤ v.T.aux_sym_9569 c (v.fld_2693 z).pt.1 := by
  have hB := DistEnnrealNs.aux_sym_5596 v (z.step c)
  rw [← aux_eq_lem_845 hB, ← add_neg_cancel c, aux_lem_19528 c (-c) hB]
  exact (aux_sym_4375 c (v.T.aux_sym_7336 _ _ hB) (aux_sym_7501 v z)).2 ((v.fld_791 z hz).1 ⟨c, rfl⟩)

theorem aux_le_lem_1704 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.fld_2693 z).pt.1 ≤ v.T.aux_sym_9569 (-M) (v.aux_sym_2528 (z.step c)) ⊔ v.T.aux_sym_9569 (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (aux_sym_6440.aux_lem_14077 hz).aux_lem_15416
  refine ⟨max M₀ R, le_max_left _ _, (v.fld_791 z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := DistEnnrealNs.aux_sym_5596 v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, aux_sym_9762.aux_eq_lem_7196, aux_eq_lem_13946, bot_le]
    refine le_sup_of_le_left (((aux_sym_4375 _ (hB _) (hB _)).2 (v.aux_sym_2528.monotone (z.anti hc))).trans ?_)
    exact aux_sym_9837 (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((aux_sym_4375 _ (hB _) aux_mem_lem_932).2 (aux_le_lem_3776 v _)).trans
      (aux_sym_9837 (by linarith) aux_mem_lem_932))

theorem aux_le_lem_1265 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.aux_sym_9569 c (v.fld_2693 z).pt.1 ≤ v.T.aux_sym_3054 φ (v.aux_sym_2528 (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := aux_le_lem_1704 v hz (c - φ) c
  have hB := DistEnnrealNs.aux_sym_5596 v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.aux_sym_7336 (-M) _ hB) (v.T.aux_sym_7336 (-(c - φ)) _ aux_mem_lem_932)
  have h1 := (aux_sym_4375 c (aux_sym_7501 v z) hs).2 hle
  rw [aux_eq_lem_4766 c (v.T.aux_sym_7336 _ _ hB) (v.T.aux_sym_7336 _ _ aux_mem_lem_932), ← aux_lem_19528 _ _ hB,
    ← aux_lem_19528 _ _ aux_mem_lem_932, show c + -(c - φ) = φ by ring] at h1
  have h2 := aux_lem_4442 (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, aux_eq_lem_845 aux_mem_lem_932, aux_eq_lem_845 hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_16223, ← h2, inf_sup_assoc_of_le _ (v.T.aux_sym_2354 φ hφ _ aux_mem_lem_932)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem dist_le_lem_342 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.aux_sym_2528 (z.step c)) (v.T.aux_sym_3054 φ (v.aux_sym_2528 (z'.step (c - φ))))).toReal
      ≤ dist (v.fld_2693 z) (v.fld_2693 z') := by
  have h1 := le_inf (aux_le_lem_643 v hz c) (aux_le_lem_3776 v (z.step c))
  have h2 := inf_comm (v.T.aux_sym_9569 c (v.fld_2693 z').pt.1) v.T.o ▸ aux_le_lem_1265 v hz' c hφ
  refine (ENNReal.toReal_mono (AuxStruct262.aux_ne_lem_71 _ _) ?_).trans (aux_sym_223.dist_le_lem_31 _ _)
  exact ((AuxStruct318.aux_le_lem_5168 _ h1 _).trans (AuxStruct318.aux_le_lem_9646 _ _ h2)).trans
    ((AuxStruct318.aux_le_lem_8682 _ _ _ _).trans (aux_eq_lem_9031 c (aux_sym_7501 v z) (aux_sym_7501 v z')).le)

end aux_sym_4249.aux_sym_9762.DistEnnrealNs
