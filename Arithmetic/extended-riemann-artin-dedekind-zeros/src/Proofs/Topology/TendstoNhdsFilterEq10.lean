module
public import Proofs.Topology.FilterEnnrealNnrealMem
import Proofs.Measure.MeasureMatrixTendsto15
import Proofs.Matrix.MatrixFilterEnnrealEqZero2
import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5924

open aux_sym_4249 aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223

variable {T : aux_sym_223} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem aux_eq_lem_3704 (h : AuxNs311 T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.aux_sym_388 Λ E) {S : T.Sub ι}
    (hS : T.AuxNs94 S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.aux_sym_4025 Λ h).aux_sym_6907 (Λ.pow ι ⊓ T.aux_sym_9569 (-E) S) n = T.aux_sym_6907 S n - T.aux_sym_6907 S Λ := by
  set X := Λ.pow ι ⊓ T.aux_sym_9569 (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (aux_sym_4249.aux_sym_223.aux_lem_26 (T.fld_1412 Unit h.1)) (T.aux_sym_7336 (-E) S hSC)
  have h_step_53387 : X ≤ T.aux_sym_9569 (-E) S := inf_le_right
  have h_step_42191 : T.aux_sym_9569 E S ≤ X := by
    refine le_inf ?_ (aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) hSC)
    calc T.aux_sym_9569 E S = S ⊓ T.aux_sym_9569 E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.aux_sym_9569 E (T.o.pow ι) := inf_le_right
      _ = (T.aux_sym_9569 E T.o).pow ι := aux_sym_4249.aux_sym_223.aux_lem_31648 E (T.fld_1412 Unit AuxNs3247.aux_mem_lem_1934)
      _ ≤ Λ.pow ι := aux_sym_4249.AuxStruct26.Sub.aux_lem_22845 hb.1
  have aux_sym_8976 : ∀ φ : ℝ, T.aux_sym_9569 (-(φ + -E)) S ≤ T.aux_sym_9569 (-φ) X := fun φ => by
    have := (aux_sym_4249.aux_sym_223.aux_sym_4375 (-φ) (T.aux_sym_7336 E S hSC) hXC).2 h_step_42191
    rwa [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have aux_sym_10764 : ∀ φ : ℝ, T.aux_sym_9569 (-φ) X ≤ T.aux_sym_9569 (-(φ + E)) S := fun φ => by
    have := (aux_sym_4249.aux_sym_223.aux_sym_4375 (-φ) hXC (T.aux_sym_7336 (-E) S hSC)).2 h_step_53387
    rwa [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have h_step_12463 : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.aux_sym_9569 (-ψ) S) S ≠ ∞ := fun ψ =>
    AuxNs3247.aux_ne_lem_138 hS inf_le_right
  have h_step_53338 : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.aux_sym_9569 (-ψ) S) ≠ ∞ := fun ψ =>
    AuxNs3247.aux_ne_lem_240 hS hn (-ψ)
  have h_step_30598 : T.rel X S ≠ ∞ := AuxNs3247.aux_ne_lem_138 hS h_step_53387
  have h_step_19008 : T.rel S X ≠ ∞ := AuxNs3247.aux_ne_lem_240 hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-ψ) S) X =
      T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-ψ) S) S + T.aux_sym_204 S X := fun ψ =>
    aux_sym_4249.aux_sym_223.aux_eq_lem_15491 (h_step_12463 ψ) (h_step_53338 ψ) h_step_19008 h_step_30598
  have lo : ∀ φ : ℝ, T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-(φ + -E)) S) X ≤ T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) X) X :=
    fun φ => AuxNs3247.aux_le_lem_8677 (inf_le_inf_left _ (aux_sym_8976 φ))
      (AuxNs3247.aux_ne_lem_8 h_step_30598 (h_step_53338 _))
      (ne_top_of_le_ne_top (AuxNs3247.aux_ne_lem_8 (h_step_12463 (φ + E)) h_step_19008)
        (AuxNs2399.aux_le_lem_5168 _ (inf_le_inf_left _ (aux_sym_10764 φ)) X))
  have hi : ∀ φ : ℝ, T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) X) X ≤ T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-(φ + E)) S) X :=
    fun φ => AuxNs3247.aux_le_lem_8677 (inf_le_inf_left _ (aux_sym_10764 φ))
      (ne_top_of_le_ne_top (AuxNs3247.aux_ne_lem_8 h_step_30598 (h_step_53338 (φ + -E)))
        (AuxNs2399.aux_le_lem_9646 _ X (inf_le_inf_left _ (aux_sym_8976 φ))))
      (AuxNs3247.aux_ne_lem_8 (h_step_12463 _) h_step_19008)
  have hΛ : T.aux_sym_6907 S Λ = T.aux_sym_204 X S := aux_sym_4249.aux_sym_223.aux_eq_lem_8850 hS h.1 hb.2
  have h_step_38412 : T.aux_sym_204 S X = -T.aux_sym_204 X S := by
    rw [aux_sym_4249.aux_sym_223.aux_sym_204, aux_sym_4249.aux_sym_223.aux_sym_204]; ring
  have tb := aux_sym_4249.aux_sym_223.tendsto_nhds_lem_52 hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-(φ + c)) S) X) atTop
      (𝓝 (T.aux_sym_6907 S n - T.aux_sym_6907 S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.aux_sym_204 S X)
    rw [h_step_38412, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), h_step_38412, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have aux_sym_7674 := aux_sym_4249.aux_sym_223.tendsto_nhds_lem_52 (T := T.aux_sym_4025 Λ h) (aux_eq_lem_5127 h hE hb hS).1 hn
  exact tendsto_nhds_unique aux_sym_7674 tX

end aux_sym_10207.AuxNs1824.AuxNs5924
